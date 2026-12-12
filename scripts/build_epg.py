#!/usr/bin/env python3
"""
Zapfy Smart EPG Builder (runs on GitHub Actions every 2 hours -> GitHub Pages CDN).

Produces one clean, deduplicated, gzipped XMLTV file per country:
  SE.xml.gz, NO.xml.gz, DK.xml.gz, FI.xml.gz, GB.xml.gz,
  DE.xml.gz, US.xml.gz, CA.xml.gz, AU.xml.gz
plus status.json summarizing channels, programmes, broken-block repairs, and live-sport overlays.

Architecture per country:
1. Multi-XMLTV Ingestion (2-3 independent XMLTV feeds per country: epgshare01, iptv-epg.org,
   Freeview-EPG for GB, epg.pw for DE, US_SPORTS1 for US).
2. Canonical Channel Unification: merges duplicate HD/SD/bracketed channel entries that normalize
   to the same Zapfy groupKey into ONE canonical <channel>, eliminating EpgMatcher ambiguity while
   preserving clean <display-name> aliases.
3. Rimlighetsvakt (Stretched-Block Sanity Filter) & 2-of-3 / Multi-Source Consensus:
   - Rejects broken stretched blocks (>= 210 min non-movie/non-sport blocks that span >= 3 normal
     programmes in another source, e.g. epgshare01's 4h40m "SEAL Team" bug on TV6).
   - Uses 2-of-3 title consensus when 3 sources cover a slot, fills internal schedule gaps (>= 25m),
     and extends tail horizon seamlessly across all sources.
4. Official Broadcaster Playout Overlay (Allente real-time tvGuideData for SE, NO, DK).
5. Confirmed Linear-TV Live Sport Overlay (Tvsporten for SE, Tvkampen for NO, SportPaTV for DK,
   Tvmatsit for FI, Live-FootballOnTV for GB, SportImTV for DE, LiveSportsOnTV for US,
   SportsToday for CA) tagged with <category>Zapfy Live</category> so the Zapfy app also lets
   verified live broadcasts override stale sitcom reruns in a user's provider XMLTV.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime as dt
import gzip
import html
import io
import json
import os
import re
import sys
import time
import urllib.request
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field
from typing import Dict, Iterable, List, Optional, Set, Tuple
from zoneinfo import ZoneInfo

USER_AGENT = "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0 Safari/537.36"

QUALITY_TOKENS = {
    "8K", "4K", "UHD", "FUHD", "2160P", "FHD", "1080", "1080P", "FULLHD",
    "HD", "720P", "720", "SD", "LQ", "480P", "576P",
    "RAW", "HEVC", "H265", "H264", "AV1", "50FPS", "60FPS", "25FPS", "30FPS", "FPS",
    "HDR", "DOLBY", "VISION",
}

COUNTRY_SUFFIX_WORDS = {
    "sverige", "sweden", "norge", "norway", "danmark", "denmark",
    "suomi", "finland", "deutschland", "germany",
}

LEADING_BRACKET_CODE = re.compile(r"^\s*\[[^\]]{1,24}\]\s*")
COUNTRY_PREFIX = re.compile(r"^\s*(?:[\[(]([A-Za-z]{2,3})[\])]\s*[|:\-–—]?|([A-Za-z]{2,3})\s*[|:\-–—])\s*")
PAREN_REGION_SUFFIX = re.compile(r"\s*\((?:S|N|D|F|SE|NO|DK|FI|UK|GB|DE|US|CA|AU)\)\s*$", re.I)
FULL_HD_RE = re.compile(r"\bFULL\s+HD\b", re.I)
NON_ALNUM = re.compile(r"[^0-9a-zA-Z\u00C0-\u024F]+")
XMLTV_TS_RE = re.compile(r"^(\d{14})(?:\s*([+-]\d{4}))?")

MOVIE_OR_LONG_HINT = re.compile(
    r"\b(film|movie|cinema|bio|live|sport|fotboll|football|soccer|ishockey|hockey|nhl|shl|"
    r"handboll|skidor|vinterstudio|dart|golf|tennis|formel\s*1|formula\s*1|ufc|boxning|boxing|"
    r"olymp|os\b|vm\b|em\b|champions\s+league|premier\s+league|allsvenskan|bundesliga|"
    r"marathon|maraton|gala|oscars?|eurovision|melodifestivalen|nobel|nyhetsmorgon|morgonstudion|"
    r"good\s+morning|breakfast|nattöppet|sändningsuppehåll)\b",
    re.I,
)

STRETCHED_MIN_MS = 210 * 60_000  # 3h 30m
GAP_FILL_MIN_MS = 25 * 60_000    # 25m
OVERLAP_SLACK_MS = 3 * 60_000    # 3m
# Zapfy (Emil 2026-12-12): catch-up channels go up to 7 days back, but the free feeds keep only
# about a day of history. Each build carries the programmes that already aired forward from the
# previously published file, so the CDN accumulates a rolling 7-day archive.
HISTORY_DAYS = 7
PAGES_BASE = os.environ.get("ZAPFY_EPG_PAGES", "https://murre87.github.io/zapfy-epg")


def normalize_channel(raw: str, country: str = "") -> Tuple[str, str]:
    """Returns (clean_base_name, group_key) matching Zapfy's ChannelNameNormalizer."""
    s = html.unescape(raw or "").strip()
    s = LEADING_BRACKET_CODE.sub("", s).strip()
    s = PAREN_REGION_SUFFIX.sub("", s).strip()
    s = FULL_HD_RE.sub("FULLHD", s)
    s = COUNTRY_PREFIX.sub("", s).strip()
    s = s.lstrip("-–—|: ").strip()

    # Strip trailing country suffix tokens like "Eurosport 1 SE" or "TV5 Finland"
    tokens = []
    for tok in re.split(r"[\s/\t]+", s):
        bare = tok.strip(".,:;|()[]-")
        if not bare:
            continue
        up = bare.upper()
        if up in QUALITY_TOKENS:
            continue
        tokens.append(bare)

    if len(tokens) > 1 and tokens[-1].lower() in COUNTRY_SUFFIX_WORDS:
        tokens.pop()
    if len(tokens) > 1 and country and tokens[-1].upper() == country.upper():
        tokens.pop()

    base = " ".join(tokens).strip()
    if not base:
        base = s
    key = NON_ALNUM.sub("", base).lower()
    # Unify "tv 2" / "tv2", "svt 1" / "svt1", "nrk 1" / "nrk1", "dr 1" / "dr1"
    return base, key


def normalize_title_key(title: str) -> str:
    t = html.unescape(title or "").lower()
    t = re.sub(r"\b(avsnitt|episode|ep\.?|del|part|s\d+e\d+|säsong\s*\d+)\b.*$", "", t)
    t = t.split(":")[0]
    return NON_ALNUM.sub("", t)[:24]


def parse_xmltv_time(raw: str) -> Optional[int]:
    m = XMLTV_TS_RE.match((raw or "").strip())
    if not m:
        return None
    ymdhms, tz = m.group(1), m.group(2)
    try:
         base = dt.datetime.strptime(ymdhms, "%Y%m%d%H%M%S")
    except ValueError:
        return None
    offset_sec = 0
    if tz:
        sign = 1 if tz[0] == "+" else -1
        offset_sec = sign * (int(tz[1:3]) * 3600 + int(tz[3:5]) * 60)
    utc_dt = (base - dt.timedelta(seconds=offset_sec)).replace(tzinfo=dt.timezone.utc)
    return int(utc_dt.timestamp() * 1000)


def format_xmltv_time(ms: int) -> str:
    d = dt.datetime.fromtimestamp(ms / 1000.0, tz=dt.timezone.utc)
    return d.strftime("%Y%m%d%H%M%S +0000")


def parse_iso_time(raw: str) -> Optional[int]:
    if not raw:
        return None
    try:
        s = raw.strip()
        if s.endswith("Z"):
            s = s[:-1] + "+00:00"
        d = dt.datetime.fromisoformat(s)
        if d.tzinfo is None:
            d = d.replace(tzinfo=dt.timezone.utc)
        return int(d.timestamp() * 1000)
    except Exception:
        return None


@dataclass
class Prog:
    start: int
    end: int
    title: str
    desc: str = ""
    category: str = ""
    icon: str = ""
    live_override: bool = False

    @property
    def duration(self) -> int:
        return self.end - self.start

    def is_suspicious_stretched(self) -> bool:
        if self.live_override or self.duration < STRETCHED_MIN_MS:
            return False
        text = f"{self.title} {self.category}"
        return MOVIE_OR_LONG_HINT.search(text) is None


@dataclass
class SourceChannelData:
    display_names: List[str] = field(default_factory=list)
    raw_ids: List[str] = field(default_factory=list)
    icon: str = ""
    progs: List[Prog] = field(default_factory=list)


def fetch_bytes(url: str, timeout: int = 35) -> bytes:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "*/*"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        data = resp.read()
    if len(data) >= 2 and data[0] == 0x1F and data[1] == 0x8B:
        data = gzip.decompress(data)
    return data


def load_xmltv_source(url: str, country: str, min_end_ms: int, max_start_ms: int) -> Dict[str, SourceChannelData]:
    raw = fetch_bytes(url, timeout=45)
    out: Dict[str, SourceChannelData] = {}
    id_to_key: Dict[str, str] = {}

    # Streaming iterparse keeps memory low even on 25 MB Freeview/US XMLTV files.
    ctx = ET.iterparse(io.BytesIO(raw), events=("end",))
    for _, elem in ctx:
        tag = elem.tag
        if tag == "channel":
            cid = (elem.attrib.get("id") or "").strip()
            names = [(d.text or "").strip() for d in elem.findall("display-name") if (d.text or "").strip()]
            icon_el = elem.find("icon")
            icon = (icon_el.attrib.get("src") or "").strip() if icon_el is not None else ""
            primary_label = names[0] if names else cid
            base, key = normalize_channel(primary_label, country)
            if len(key) < 2 and cid:
                base, key = normalize_channel(cid.split(".")[0], country)
            if len(key) >= 2 and cid:
                id_to_key[cid] = key
                bucket = out.setdefault(key, SourceChannelData())
                if base and base not in bucket.display_names:
                    bucket.display_names.append(base)
                for n in names:
                    clean_n = LEADING_BRACKET_CODE.sub("", n).strip().lstrip("- ").strip()
                    if clean_n and clean_n not in bucket.display_names:
                        bucket.display_names.append(clean_n)
                if cid not in bucket.raw_ids:
                    bucket.raw_ids.append(cid)
                if icon and not bucket.icon:
                    bucket.icon = icon
            elem.clear()
        elif tag == "programme":
            cid = (elem.attrib.get("channel") or "").strip()
            key = id_to_key.get(cid)
            if key:
                st = parse_xmltv_time(elem.attrib.get("start") or "")
                en = parse_xmltv_time(elem.attrib.get("stop") or "")
                if st is not None and en is not None and en > st and en > min_end_ms and st < max_start_ms:
                    title = (elem.findtext("title") or "").strip()
                    if title:
                        desc = (elem.findtext("desc") or "").strip()
                        cat = (elem.findtext("category") or "").strip()
                        icon_el = elem.find("icon")
                        p_icon = (icon_el.attrib.get("src") or "").strip() if icon_el is not None else ""
                        out[key].progs.append(Prog(st, en, title, desc, cat, p_icon))
            elem.clear()

    for bucket in out.values():
        bucket.progs = dedup_timeline(bucket.progs)
    return out


def load_previous_history(country: str, min_end_ms: int, now_ms: int) -> Dict[str, List[Prog]]:
    """Already-aired programmes from the last published <CC>.xml.gz, keyed like build keys."""
    try:
        raw = fetch_bytes(f"{PAGES_BASE}/{country}.xml.gz", timeout=45)
    except Exception as e:
        print(f"[warn] [{country}] no previous file for history: {e}", file=sys.stderr)
        return {}
    prefix = f"zapfy.{country.lower()}."
    out: Dict[str, List[Prog]] = {}
    try:
        for _, elem in ET.iterparse(io.BytesIO(raw), events=("end",)):
            if elem.tag == "programme":
                cid = (elem.attrib.get("channel") or "").strip()
                if cid.startswith(prefix):
                    st = parse_xmltv_time(elem.attrib.get("start") or "")
                    en = parse_xmltv_time(elem.attrib.get("stop") or "")
                    title = (elem.findtext("title") or "").strip()
                    if st is not None and en is not None and en > st and en > min_end_ms and st < now_ms and title:
                        icon_el = elem.find("icon")
                        cat = (elem.findtext("category") or "").strip()
                        out.setdefault(cid[len(prefix):], []).append(Prog(
                            st, en, title,
                            (elem.findtext("desc") or "").strip(),
                            cat,
                            (icon_el.attrib.get("src") or "").strip() if icon_el is not None else "",
                            live_override=cat == "Sport · Live",
                        ))
            if elem.tag in ("programme", "channel"):
                elem.clear()
    except ET.ParseError as e:
        print(f"[warn] [{country}] previous file unreadable: {e}", file=sys.stderr)
        return {}
    for k in out:
        out[k].sort(key=lambda p: p.start)
    return out


def prepend_history(merged: List[Prog], history: List[Prog]) -> List[Prog]:
    """Aired programmes from earlier builds, only before the fresh sources' first programme."""
    if not history:
        return merged
    fresh_start = merged[0].start if merged else None
    older = [p for p in history if fresh_start is None or p.end <= fresh_start + OVERLAP_SLACK_MS]
    if not older:
        return merged
    if fresh_start is not None:
        older[-1:] = [Prog(o.start, min(o.end, fresh_start), o.title, o.desc, o.category, o.icon, o.live_override)
                      for o in older[-1:] if min(o.end, fresh_start) > o.start]
    return older + merged


def dedup_timeline(progs: List[Prog]) -> List[Prog]:
    if len(progs) < 2:
        return list(progs)
    # Prefer live_override first, then non-stretched normal blocks, then longer blocks on exact tie.
    ordered = sorted(
        progs,
        key=lambda p: (
            p.start,
            0 if p.live_override else (2 if p.is_suspicious_stretched() else 1),
            -p.end,
        ),
    )
    out: List[Prog] = []
    last_end = -1
    for p in ordered:
        if last_end != -1 and p.start < last_end - OVERLAP_SLACK_MS:
            continue
        out.append(p)
        last_end = max(last_end, p.end)
    return out


def clean_ws(s: str) -> str:
    return re.sub(r"\s+", " ", (s or "")).strip()


def splice_override(timeline: List[Prog], ov: Prog) -> List[Prog]:
    """Splices a verified live programme into timeline, trimming or replacing stale overlapping blocks."""
    ov = Prog(ov.start, ov.end, clean_ws(ov.title), clean_ws(ov.desc), ov.category, ov.icon, ov.live_override)
    # Snap ov.end forward across a <=20m studio bridge if the next programme starts within 20m after ov.end.
    next_starts = [p.start for p in timeline if ov.end < p.start <= ov.end + 20 * 60_000]
    if next_starts:
        ov = Prog(ov.start, min(next_starts), ov.title, ov.desc, ov.category, ov.icon, ov.live_override)

    out: List[Prog] = []
    for p in timeline:
        if ov is None or p.end <= ov.start + OVERLAP_SLACK_MS or p.start >= ov.end - OVERLAP_SLACK_MS:
            out.append(p)
            continue
        # If existing entry already describes the exact same title/sport at ~same start, enrich & keep live tag
        if abs(p.start - ov.start) <= 15 * 60_000 and normalize_title_key(p.title) == normalize_title_key(ov.title):
            merged = Prog(
                start=p.start,
                end=max(p.end, ov.end),
                title=clean_ws(p.title),
                desc=clean_ws(p.desc) or ov.desc,
                category=ov.category if ov.live_override else (ov.category or p.category),
                icon=p.icon or ov.icon,
                live_override=p.live_override or ov.live_override,
            )
            out.append(merged)
            ov = None  # already represented
            continue
        # Trim left piece if at least 15 minutes remain before ov.start
        if p.start < ov.start - 15 * 60_000:
            out.append(Prog(p.start, ov.start, p.title, p.desc, p.category, p.icon, p.live_override))
        # Trim right piece if at least 15 minutes remain after ov.end
        if p.end > ov.end + 15 * 60_000:
            out.append(Prog(ov.end, p.end, p.title, p.desc, p.category, p.icon, p.live_override))
    if ov is not None:
        out.append(ov)
    out.sort(key=lambda x: (x.start, x.end))
    return out


def merge_channel_sources(source_lists: List[List[Prog]]) -> Tuple[List[Prog], int]:
    """
    Merges 1..N XMLTV timelines for a single channel with:
    1. Stretched-block sanity filter (Rimlighetsvakt): replaces >=3.5h suspicious blocks when another
       source has >=3 normal programmes in that window.
    2. 2-of-3 title consensus when >=3 XMLTV sources exist.
    3. Gap filling (>=25m holes) and tail continuation.
    Returns (merged_timeline, broken_blocks_repaired).
    """
    non_empty = [lst for lst in source_lists if lst]
    if not non_empty:
        return [], 0
    if len(non_empty) == 1:
        return non_empty[0], 0

    repaired = 0
    # Score sources to pick the healthiest primary base: fewer suspicious stretched blocks + more entries.
    def health_score(lst: List[Prog]) -> Tuple[int, int]:
        stretched = sum(1 for p in lst if p.is_suspicious_stretched())
        return (-stretched * 50 + len(lst), max(p.end for p in lst))

    ranked = sorted(non_empty, key=health_score, reverse=True)
    primary = list(ranked[0])
    others = ranked[1:]

    # Pass 1: Repair any remaining suspicious stretched blocks in primary using others
    cleaned: List[Prog] = []
    for p in primary:
        replaced = False
        if p.is_suspicious_stretched():
            for alt in others:
                inside = [
                    q for q in alt
                    if q.end > p.start + 5 * 60_000
                    and q.start < p.end - 5 * 60_000
                    and not q.is_suspicious_stretched()
                ]
                if len(inside) >= 3:
                    for q in inside:
                        st = max(q.start, p.start)
                        en = min(q.end, p.end)
                        if en - st >= 10 * 60_000:
                            cleaned.append(Prog(st, en, q.title, q.desc, q.category, q.icon))
                    repaired += 1
                    replaced = True
                    break
        if not replaced:
            cleaned.append(p)

    # Pass 2: 2-of-3 majority vote when >=3 sources exist
    if len(ranked) >= 3:
        voted: List[Prog] = []
        for p in cleaned:
            mid = (p.start + p.end) // 2
            p_key = normalize_title_key(p.title)
            alt_matches: List[Prog] = []
            for alt in others:
                hit = next((q for q in alt if q.start <= mid < q.end and not q.is_suspicious_stretched()), None)
                if hit:
                    alt_matches.append(hit)
            if len(alt_matches) >= 2:
                k0 = normalize_title_key(alt_matches[0].title)
                k1 = normalize_title_key(alt_matches[1].title)
                if k0 and k0 == k1 and k0 != p_key:
                    winner = alt_matches[0]
                    voted.append(Prog(p.start, p.end, winner.title, winner.desc or p.desc, winner.category or p.category, winner.icon or p.icon))
                    continue
            voted.append(p)
        cleaned = voted

    # Pass 3: Fill internal gaps (>= 25 min) from secondary sources
    cleaned.sort(key=lambda x: x.start)
    filled: List[Prog] = []
    for idx, p in enumerate(cleaned):
        if idx > 0:
            prev_end = filled[-1].end
            if p.start - prev_end >= GAP_FILL_MIN_MS:
                for alt in others:
                    gap_items = [
                        q for q in alt
                        if q.start >= prev_end - OVERLAP_SLACK_MS
                        and q.end <= p.start + OVERLAP_SLACK_MS
                        and not q.is_suspicious_stretched()
                    ]
                    if gap_items:
                        filled.extend(gap_items)
                        break
        filled.append(p)

    # Pass 4: Tail continuation beyond primary's horizon
    horizon = max((p.end for p in filled), default=-1)
    for alt in others:
        tail = [q for q in alt if q.start >= horizon - 60_000 and q.end > horizon]
        if tail:
            filled.extend(tail)
            horizon = max(horizon, max(q.end for q in tail))

    return dedup_timeline(filled), repaired


# ---- Official Nordic Broadcaster Playout (Allente SE / NO / DK) ----

ALLENTE_URLS = {
    "SE": "https://www.allente.se/tv-guide/",
    "NO": "https://www.allente.no/tv-guide/",
    "DK": "https://www.allente.dk/tv-guide/",
}


def fetch_allente_playout(country: str) -> Dict[str, List[Prog]]:
    url = ALLENTE_URLS.get(country)
    if not url:
        return {}
    try:
        html_text = fetch_bytes(url, timeout=20).decode("utf-8", "ignore")
        idx = html_text.find('"tvGuideData":')
        if idx == -1:
            return {}
        decoder = json.JSONDecoder()
        obj, _ = decoder.raw_decode(html_text[idx + len('"tvGuideData":'):])
        out: Dict[str, List[Prog]] = {}
        for ch in obj.get("channels", []):
            name = ch.get("name") or ""
            _, key = normalize_channel(name, country)
            if len(key) < 2:
                continue
            progs: List[Prog] = []
            for p in ch.get("programs", []):
                st = parse_iso_time(p.get("eventStart") or "")
                en = parse_iso_time(p.get("eventEnd") or "")
                title = (p.get("title") or "").strip()
                if st and en and en > st and title:
                    desc = (p.get("shortDescription") or "").strip()
                    genres = [g for g in (p.get("genres") or []) if g]
                    is_sport = any("sport" in g.lower() for g in genres)
                    cat = "Sport · Live" if is_sport else (genres[0] if genres else "")
                    progs.append(Prog(st, en, title, desc, cat, live_override=is_sport))
            if progs:
                out.setdefault(key, []).extend(progs)
        return out
    except Exception as e:
        print(f"[warn] Allente {country} overlay skipped: {e}", file=sys.stderr)
        return {}


# ---- Linear-TV Live Sport Overlays per Country ----

RONIN_SPORT_CHANNELS: Dict[str, Tuple[str, List[Tuple[str, str]]]] = {
    "SE": (
        "https://www.tvsporten.nu/kanal",
        [
            ("svt1", "SVT1"), ("svt2", "SVT2"), ("svt24", "SVT24"), ("kunskapskanalen", "Kunskapskanalen"),
            ("tv3", "TV3"), ("tv4", "TV4"), ("kanal-5", "Kanal 5"), ("tv6", "TV6"),
            ("sjuan", "Sjuan"), ("kanal-9", "Kanal 9"), ("tv10", "TV10"), ("tv12", "TV12"),
            ("sportkanalen", "Sportkanalen"), ("viaplay-sport", "Viaplay Sport"),
            ("v-sport-premium", "V Sport Premium"), ("v-sport-fotboll", "V Sport Fotboll"),
            ("v-sport-motor", "V Sport Motor"), ("v-sport-vinter", "V Sport Vinter"),
            ("v-sport-golf", "V Sport Golf"), ("v-sport-extra", "V Sport Extra"), ("v-sport-1", "V Sport 1"),
            ("tv4-fotboll", "TV4 Fotboll"), ("tv4-hockey", "TV4 Hockey"),
            ("tv4-motor", "TV4 Motor"), ("tv4-tennis", "TV4 Tennis"),
            ("eurosport-1-se", "Eurosport 1"), ("eurosport-2-se", "Eurosport 2"),
        ],
    ),
    "NO": (
        "https://www.tvkampen.com/kanal",
        [
            ("nrk-1", "NRK1"), ("nrk-2", "NRK2"), ("nrk-3", "NRK3"),
            ("tv-2-direkte", "TV 2 Direkte"), ("tv-2-sport-1", "TV 2 Sport 1"), ("tv-2-sport-2", "TV 2 Sport 2"),
            ("tv2-sport-premium", "TV 2 Sport Premium"), ("tv-norge", "TVNorge"), ("rex", "REX"),
            ("tv3-no", "TV3"), ("tv3plus", "Viasat 4"), ("tv6-norge", "TV6"),
            ("v-sport-1-no", "V Sport 1"), ("v-sport-2-no", "V Sport 2"), ("v-sport-3-no", "V Sport 3"),
            ("v-sport-premier-league", "V Sport Premier League"), ("eurosport-norge", "Eurosport Norge"),
            ("eurosport-1-no", "Eurosport 1"),
        ],
    ),
    "DK": (
        "https://www.sportpatv.dk/channel",
        [
            ("dr1", "DR1"), ("dr2", "DR2"), ("tv-2-danmark", "TV 2"),
            ("tv-2-sport", "TV 2 Sport"), ("tv-2-sport-x", "TV 2 Sport X"),
            ("tv3-dk", "TV3"), ("tv3-plus", "TV3+"), ("tv3-max", "TV3 MAX"), ("tv3-sport", "TV3 Sport"),
            ("kanal-5-dk", "Kanal 5"), ("6eren", "6'eren"), ("canal-9", "Canal 9"),
            ("eurosport-1-dk", "Eurosport 1"), ("eurosport-2-dk", "Eurosport 2"),
        ],
    ),
    "FI": (
        "https://www.tvmatsit.com/kanava",
        [
            ("yle-tv1", "Yle TV1"), ("yle-tv2", "Yle TV2"), ("mtv3", "MTV3"), ("nelonen", "Nelonen"),
            ("mtv-sub", "Sub"), ("kutonen", "Kutonen"), ("jim", "Jim"), ("tv5-finland", "TV5"),
            ("viaplay-tv", "Viaplay TV"), ("mtv-urheilu-1", "MTV Urheilu 1"), ("mtv-urheilu-2", "MTV Urheilu 2"),
            ("v-sport-1-suomi", "V Sport 1 Suomi"), ("v-sport-2-suomi", "V Sport 2 Suomi"),
            ("v-sport-premium-fi", "V Sport Premium"), ("v-sport-vinter-fi", "V Sport Vinter"),
            ("eurosport-1-fi", "Eurosport 1"), ("eurosport-2-fi", "Eurosport 2"),
        ],
    ),
    "DE": (
        "https://www.sportimtv.net/channel",
        [
            ("das-erste", "Das Erste"), ("zdf", "ZDF"), ("rtl", "RTL"), ("sat-1", "SAT.1"),
            ("pro-sieben", "ProSieben"), ("pro-sieben-maxx", "ProSieben MAXX"),
            ("sport1", "SPORT1"), ("df1", "DF1"), ("eurosport-1-de", "Eurosport 1"), ("eurosport-2-de", "Eurosport 2"),
            ("sky-top-event", "Sky Sport Top Event"), ("sky-bundesliga-1", "Sky Sport Bundesliga 1"),
            ("sky-sport-premier-league", "Sky Sport Premier League"), ("sky-sports-f1", "Sky Sport F1"),
        ],
    ),
    "US": (
        "https://www.livesportsontv.com/channel",
        [
            ("abc", "ABC"), ("cbs", "CBS"), ("nbc", "NBC"), ("fox", "FOX"),
            ("espn", "ESPN"), ("espn2", "ESPN2"), ("fs1", "FS1"), ("fs2", "FS2"),
            ("tnt", "TNT"), ("tbs", "TBS"), ("usa-network", "USA Network"),
            ("cbs-sports-network", "CBS Sports Network"), ("nfl-network", "NFL Network"),
            ("nba-tv", "NBA TV"), ("nhl-network", "NHL Network"), ("golf-channel", "Golf Channel"),
        ],
    ),
    "CA": (
        "https://www.sportstoday.ca/channel",
        [
            ("cbc", "CBC"), ("ctv", "CTV"), ("city", "Citytv"),
            ("sportsnet-one", "Sportsnet ONE"), ("sportsnet-360", "Sportsnet 360"),
            ("tsn1", "TSN1"), ("tsn2", "TSN2"), ("tsn3", "TSN3"), ("tsn4", "TSN4"), ("tsn5", "TSN5"),
            ("rds", "RDS"),
        ],
    ),
}

SPORT_DURATION_MIN_BY_TYPE = {
    "fotboll": 125, "football": 125, "soccer": 125,
    "ishockey": 155, "ice hockey": 155, "hockey": 155,
    "handboll": 100, "handball": 100,
    "basket": 145, "basketball": 145,
    "american football": 195, "amerikansk fotboll": 195,
    "vintersport": 105, "winter sports": 105,
    "motorsport": 135, "golf": 180, "tennis": 150, "dart": 210, "darts": 210,
}


def extract_new_fixtures_from_rsc(html_text: str) -> List[dict]:
    chunks = re.findall(r'self\.__next_f\.push\(\[1,"(.*?)"\]\)', html_text, re.S)
    joined_parts = []
    for c in chunks:
        try:
            joined_parts.append(json.loads('"' + c + '"'))
        except Exception:
            pass
    joined = "".join(joined_parts) if joined_parts else html_text.replace('\\"', '"')

    fixtures: List[dict] = []
    decoder = json.JSONDecoder()
    for m in re.finditer(r'"newFixtures"\s*:\s*\[', joined):
        arr_start = joined.find("[", m.start())
        try:
            arr, _ = decoder.raw_decode(joined[arr_start:])
            if isinstance(arr, list):
                fixtures.extend(x for x in arr if isinstance(x, dict))
        except Exception:
            continue
    return fixtures


def fetch_ronin_sport_overlays(country: str) -> Dict[str, List[Prog]]:
    cfg = RONIN_SPORT_CHANNELS.get(country)
    if not cfg:
        return {}
    base_url, channels = cfg
    out: Dict[str, List[Prog]] = {}

    def fetch_one(slug_and_name: Tuple[str, str]) -> Tuple[str, List[Prog]]:
        slug, canonical_name = slug_and_name
        _, ch_key = normalize_channel(canonical_name, country)
        progs: List[Prog] = []
        try:
            text = fetch_bytes(f"{base_url}/{slug}", timeout=15).decode("utf-8", "ignore")
            fixtures = extract_new_fixtures_from_rsc(text)
            for fx in fixtures:
                st = parse_iso_time(fx.get("date") or "")
                if not st:
                    continue
                home = ((fx.get("home_team") or {}).get("name") if isinstance(fx.get("home_team"), dict) else fx.get("home_team_name")) or ""
                away = ((fx.get("away_team") or {}).get("name") if isinstance(fx.get("away_team"), dict) else fx.get("away_team_name")) or ""
                raw_title = (fx.get("title") or "").strip()
                league = (fx.get("league") or "").strip()
                sport = (fx.get("sport") or "").strip()
                extra = (fx.get("additional_info") or "").strip()

                if home and away:
                    match_label = f"{home} – {away}"
                else:
                    match_label = raw_title
                if not match_label:
                    continue

                full_title = f"{league}: {match_label}" if league and league.lower() not in match_label.lower() else match_label
                dur_min = SPORT_DURATION_MIN_BY_TYPE.get(sport.lower(), 120)
                en = st + dur_min * 60_000
                desc_parts = [x for x in [sport, league, extra] if x]
                desc = " · ".join(dict.fromkeys(desc_parts))
                cat_label = f"{sport} · Live" if sport else "Sport · Live"
                progs.append(Prog(st, en, full_title, desc, cat_label, live_override=True))
        except Exception:
            pass
        return ch_key, dedup_timeline(progs)

    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        for ch_key, progs in pool.map(fetch_one, channels):
            if ch_key and progs:
                out.setdefault(ch_key, []).extend(progs)
    return out


def fetch_uk_football_overlays() -> Dict[str, List[Prog]]:
    """Parses linear UK TV broadcasts (BBC, ITV, Sky Sports, TNT Sports, Channel 4) from live-footballontv.com."""
    out: Dict[str, List[Prog]] = {}
    uk_tz = ZoneInfo("Europe/London")
    linear_prefixes = ("bbc one", "bbc two", "bbc scotland", "itv1", "itv4", "channel 4", "sky sports", "sky mix", "tnt sports", "premier sports")
    try:
        text = fetch_bytes("https://www.live-footballontv.com/", timeout=20).decode("utf-8", "ignore")
        # Walk date headers and fixtures in document order
        token_re = re.compile(
            r'<div class="fixture-date"[^>]*>([^<]+)</div>|'
            r'<div class="fixture">(.*?)</div>\s*</div>\s*</div>',
            re.S,
        )
        current_date: Optional[dt.date] = None
        for m in token_re.finditer(text):
            if m.group(1):
                raw_d = re.sub(r"(\d+)(st|nd|rd|th)", r"\1", m.group(1).strip())
                for fmt in ("%A %d %B %Y", "%a %d %b %Y"):
                    try:
                        current_date = dt.datetime.strptime(raw_d, fmt).date()
                        break
                    except ValueError:
                        pass
            elif m.group(2) and current_date:
                block = m.group(2)
                tm = re.search(r'fixture__time[^>]*>(\d{1,2}):(\d{2})<', block)
                teams_m = re.search(r'fixture__teams[^>]*>([^<]+)<', block)
                comp_m = re.search(r'fixture__competition[^>]*>([^<]+)<', block)
                pills = re.findall(r'channel-pill[^>]*>([^<]+)<', block)
                if not (tm and teams_m and pills):
                    continue
                hh, mm = int(tm.group(1)), int(tm.group(2))
                local_dt = dt.datetime(current_date.year, current_date.month, current_date.day, hh, mm, tzinfo=uk_tz)
                st = int(local_dt.astimezone(dt.timezone.utc).timestamp() * 1000)
                en = st + 125 * 60_000
                teams = html.unescape(teams_m.group(1)).strip().replace(" v ", " – ")
                comp = html.unescape(comp_m.group(1)).strip() if comp_m else ""
                title = f"{comp}: {teams}" if comp else teams
                desc = f"Live Football · {comp}" if comp else "Live Football"
                for pill in pills:
                    ch_name = html.unescape(pill).strip()
                    low = ch_name.lower()
                    if any(low.startswith(pref) for pref in linear_prefixes) and "iplayer" not in low and "website" not in low and "app" not in low and "+" not in low:
                        _, key = normalize_channel(ch_name, "GB")
                        if len(key) >= 2:
                            out.setdefault(key, []).append(Prog(st, en, title, desc, "Football · Live", live_override=True))
    except Exception as e:
        print(f"[warn] UK live football overlay skipped: {e}", file=sys.stderr)
    for k in list(out.keys()):
        out[k] = dedup_timeline(out[k])
    return out


# ---- Country Catalogue ----

COUNTRY_XMLTV_FEEDS: Dict[str, List[str]] = {
    "SE": [
        "https://iptv-epg.org/files/epg-se.xml.gz",
        "https://epgshare01.online/epgshare01/epg_ripper_SE1.xml.gz",
    ],
    "NO": [
        "https://iptv-epg.org/files/epg-no.xml.gz",
        "https://epgshare01.online/epgshare01/epg_ripper_NO1.xml.gz",
    ],
    "DK": [
        "https://iptv-epg.org/files/epg-dk.xml.gz",
        "https://epgshare01.online/epgshare01/epg_ripper_DK1.xml.gz",
    ],
    "FI": [
        "https://iptv-epg.org/files/epg-fi.xml.gz",
        "https://epgshare01.online/epgshare01/epg_ripper_FI1.xml.gz",
    ],
    "GB": [
        "https://raw.githubusercontent.com/dp247/Freeview-EPG/master/epg.xml",
        "https://epgshare01.online/epgshare01/epg_ripper_UK1.xml.gz",
        "https://iptv-epg.org/files/epg-gb.xml.gz",
    ],
    "DE": [
        "https://iptv-epg.org/files/epg-de.xml.gz",
        "https://epgshare01.online/epgshare01/epg_ripper_DE1.xml.gz",
        "https://epg.pw/xmltv/epg_DE.xml.gz",
    ],
    "US": [
        "https://epgshare01.online/epgshare01/epg_ripper_US2.xml.gz",
        "https://epgshare01.online/epgshare01/epg_ripper_US_SPORTS1.xml.gz",
        "https://iptv-epg.org/files/epg-us.xml.gz",
    ],
    "CA": [
        "https://epgshare01.online/epgshare01/epg_ripper_CA2.xml.gz",
        "https://iptv-epg.org/files/epg-ca.xml.gz",
    ],
    "AU": [
        "https://epgshare01.online/epgshare01/epg_ripper_AU1.xml.gz",
        "https://iptv-epg.org/files/epg_au.xml.gz",
    ],
}
# Fix AU iptv-epg hyphenated filename verified earlier:
COUNTRY_XMLTV_FEEDS["AU"][1] = "https://iptv-epg.org/files/epg-au.xml.gz"


def build_country(country: str, out_dir: str, now_ms: int) -> dict:
    t0 = time.time()
    min_end_ms = now_ms - HISTORY_DAYS * 86400_000  # 7-day archive for catch-up channels
    days_ahead = 5 if country == "US" else 8
    max_start_ms = now_ms + days_ahead * 86400_000

    feeds = COUNTRY_XMLTV_FEEDS[country]
    loaded_sources: List[Dict[str, SourceChannelData]] = []
    for url in feeds:
        try:
            data = load_xmltv_source(url, country, min_end_ms, max_start_ms)
            if data:
                loaded_sources.append(data)
                print(f"[{country}] loaded {len(data)} channels from {url}")
        except Exception as e:
            print(f"[warn] [{country}] failed XMLTV {url}: {e}", file=sys.stderr)

    if not loaded_sources:
        raise RuntimeError(f"No XMLTV sources succeeded for {country}")

    history = load_previous_history(country, min_end_ms, now_ms)
    history_progs = 0

    allente = fetch_allente_playout(country)
    sport_overlays = fetch_uk_football_overlays() if country == "GB" else fetch_ronin_sport_overlays(country)

    all_keys: Set[str] = set()
    for src in loaded_sources:
        all_keys.update(src.keys())

    out_path = os.path.join(out_dir, f"{country}.xml.gz")
    total_channels = 0
    total_progs = 0
    repaired_blocks = 0
    live_spliced = 0

    with gzip.open(out_path, "wt", encoding="utf-8", compresslevel=6) as gz:
        gz.write('<?xml version="1.0" encoding="UTF-8"?>\n')
        gz.write(f'<tv generator-info-name="Zapfy Smart EPG ({country})">\n')

        sorted_keys = sorted(all_keys)
        merged_by_key: Dict[str, List[Prog]] = {}
        meta_by_key: Dict[str, Tuple[str, List[str], str]] = {}

        for key in sorted_keys:
            display_names: List[str] = []
            raw_ids: List[str] = []
            icon = ""
            timelines: List[List[Prog]] = []

            for src in loaded_sources:
                ch = src.get(key)
                if not ch:
                    continue
                for n in ch.display_names:
                    if n not in display_names:
                        display_names.append(n)
                for rid in ch.raw_ids:
                    if rid not in raw_ids:
                        raw_ids.append(rid)
                if ch.icon and not icon:
                    icon = ch.icon
                if ch.progs:
                    timelines.append(ch.progs)

            merged, rep = merge_channel_sources(timelines)
            repaired_blocks += rep

            # Apply official broadcaster playout (Allente SE/NO/DK)
            for ov in sorted(allente.get(key, []), key=lambda x: x.start, reverse=True):
                if ov.end > min_end_ms and ov.start < max_start_ms:
                    merged = splice_override(merged, ov)

            # Apply confirmed linear-TV live sport overlays (highest priority!)
            for ov in sorted(sport_overlays.get(key, []), key=lambda x: x.start, reverse=True):
                if ov.end > min_end_ms and ov.start < max_start_ms:
                    merged = splice_override(merged, ov)
                    live_spliced += 1

            before = len(merged)
            merged = prepend_history(merged, history.get(key, []))
            history_progs += len(merged) - before

            if not merged:
                continue

            # Distinct zapfy.<cc>.<key> id guarantees matchedEpgId never collides with a provider's
            # own tvg-id ("TV6.se"), while keeping upstream ids as <display-name> aliases for matching.
            clean_id = f"zapfy.{country.lower()}.{key}"
            aliases = list(dict.fromkeys(display_names + [r for r in raw_ids if not r.startswith("[")]))[:6]
            if not aliases:
                aliases = [clean_id]

            merged_by_key[key] = merged
            meta_by_key[key] = (clean_id, aliases, icon)

        # Write all <channel> elements first (XMLTV standard)
        for key in sorted_keys:
            if key not in meta_by_key:
                continue
            clean_id, aliases, icon = meta_by_key[key]
            esc_id = html.escape(clean_id, quote=True)
            gz.write(f'  <channel id="{esc_id}">\n')
            for al in aliases:
                gz.write(f"    <display-name>{html.escape(al)}</display-name>\n")
            if icon:
                gz.write(f'    <icon src="{html.escape(icon, quote=True)}"/>\n')
            gz.write("  </channel>\n")
            total_channels += 1

        # Write all <programme> elements
        for key in sorted_keys:
            if key not in merged_by_key:
                continue
            clean_id = html.escape(meta_by_key[key][0], quote=True)
            for p in merged_by_key[key]:
                st_s = format_xmltv_time(p.start)
                en_s = format_xmltv_time(p.end)
                gz.write(f'  <programme start="{st_s}" stop="{en_s}" channel="{clean_id}">\n')
                gz.write(f"    <title>{html.escape(p.title)}</title>\n")
                if p.desc:
                    gz.write(f"    <desc>{html.escape(p.desc)}</desc>\n")
                cat = p.category or ("Sport · Live" if p.live_override else "")
                if cat:
                    gz.write(f"    <category>{html.escape(cat)}</category>\n")
                if p.icon:
                    gz.write(f'    <icon src="{html.escape(p.icon, quote=True)}"/>\n')
                gz.write("  </programme>\n")
                total_progs += 1

        gz.write("</tv>\n")

    size_bytes = os.path.getsize(out_path)
    elapsed = round(time.time() - t0, 1)
    summary = {
        "country": country,
        "file": f"{country}.xml.gz",
        "sizeBytes": size_bytes,
        "channels": total_channels,
        "programmes": total_progs,
        "repairedStretchedBlocks": repaired_blocks,
        "liveSportOverlays": live_spliced,
        "sourcesUsed": len(loaded_sources),
        "historyProgrammes": history_progs,
        "oldestStartUtc": dt.datetime.fromtimestamp(
            min((v[0].start for v in merged_by_key.values() if v), default=now_ms) / 1000.0, tz=dt.timezone.utc,
        ).isoformat(),
        "elapsedSec": elapsed,
    }
    print(f"[{country}] DONE in {elapsed}s -> {total_channels} ch, {total_progs} progs, repaired={repaired_blocks}, liveSport={live_spliced}, size={size_bytes // 1024} KB")
    return summary


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default="dist", help="Output directory for <CC>.xml.gz and status.json")
    ap.add_argument("--countries", default=",".join(COUNTRY_XMLTV_FEEDS.keys()), help="Comma-separated ISO codes")
    args = ap.parse_args()

    os.makedirs(args.out, exist_ok=True)
    now_ms = int(time.time() * 1000)
    countries = [c.strip().upper() for c in args.countries.split(",") if c.strip()]

    results = []
    failures = []
    for c in countries:
        try:
            results.append(build_country(c, args.out, now_ms))
        except Exception as e:
            print(f"[ERROR] {c} failed: {e}", file=sys.stderr)
            failures.append({"country": c, "error": str(e)})

    status = {
        "generatedAtUtc": dt.datetime.fromtimestamp(now_ms / 1000.0, tz=dt.timezone.utc).isoformat(),
        "countries": results,
        "failures": failures,
    }
    with open(os.path.join(args.out, "status.json"), "w", encoding="utf-8") as f:
        json.dump(status, f, indent=2, ensure_ascii=False)

    return 0 if results else 1


if __name__ == "__main__":
    raise SystemExit(main())
