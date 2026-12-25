#!/usr/bin/env python3
"""UHFT v6.0 — Air-Gapped Desktop & Mobile Atlas Verifier, Index Auto-Linker & SHA-256 Auditor.

Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
License: MIT OR CC0-1.0
Run:
  python -W error scripts/verify_atlas_airgap_and_sha256.py --dir ./atlas [--sync-index] [--pii-terms-file ...] [--write-sums]
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import sys

RETIRED_LITERALS = [
    "0.4930", "0.48586377", "3.479e16", "1.6e37", "v4.12.0",
    "0.330058", "0.54870063", "7.722124", "7.335802", "132.976986", "0.97500",
]

PII_PATTERNS = [
    ("windows_user_path", re.compile(r"[A-Za-z]:\\Users\\[^\s\"'`]+", re.I)),
    ("msys_user_path", re.compile(r"/[a-z]/Users/[^\s\"'`]+", re.I)),
    ("windows_host_tag", re.compile(r"\bDESKTOP-[A-Z0-9]{5,}\b")),
    ("personal_email", re.compile(r"\b[A-Za-z0-9._%+-]+@(?:gmail|outlook|hotmail|yahoo|icloud|protonmail|proton)\.[A-Za-z]{2,}\b", re.I)),
]


def sha256_file(p: pathlib.Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify UHFT v6.0 Air-Gapped Atlases (0 external URLs, 0 PII, 0 v5.9 drift)")
    ap.add_argument("--dir", required=True, help="Path to atlas directory")
    ap.add_argument("--pii-terms-file", default="", help="Optional offline PII terms file")
    ap.add_argument("--sync-index", action="store_true", help="Auto-update atlas/index.html hrefs to match actual Desktop & Mobile HTML filenames")
    ap.add_argument("--write-sums", action="store_true", help="Write ATLAS_SHA256SUMS.txt inside atlas dir")
    args = ap.parse_args()

    atlas_dir = pathlib.Path(args.dir).resolve()
    if not atlas_dir.is_dir():
        print(f"[ERROR] Atlas directory not found: {atlas_dir}", file=sys.stderr)
        return 2

    pii_terms: list[str] = []
    if args.pii_terms_file:
        pf = pathlib.Path(args.pii_terms_file).expanduser().resolve()
        pii_terms = [ln.strip() for ln in pf.read_text(encoding="utf-8").splitlines() if ln.strip() and not ln.startswith("#")]

    html_files = sorted(atlas_dir.glob("*.html"))
    desktop_candidates = [p.name for p in html_files if p.name != "index.html" and "mobile" not in p.name.lower()]
    mobile_candidates = [p.name for p in html_files if p.name != "index.html" and "mobile" in p.name.lower()]

    if args.sync_index and (atlas_dir / "index.html").is_file():
        idx_path = atlas_dir / "index.html"
        idx_txt = idx_path.read_text(encoding="utf-8")
        if desktop_candidates:
            idx_txt = re.sub(
                r'(id="card-desktop"\s+href=")\./[^"]+(")',
                rf'\1./{desktop_candidates[0]}\2',
                idx_txt,
            )
            print(f"[SYNC] index.html Desktop link -> ./{desktop_candidates[0]}")
        if mobile_candidates:
            idx_txt = re.sub(
                r'(id="card-mobile"\s+href=")\./[^"]+(")',
                rf'\1./{mobile_candidates[0]}\2',
                idx_txt,
            )
            print(f"[SYNC] index.html Mobile link  -> ./{mobile_candidates[0]}")
        idx_path.write_text(idx_txt, encoding="utf-8", newline="\n")

    failures = []
    report_files = []
    for p in sorted(atlas_dir.rglob("*")):
        if not p.is_file() or p.name == "ATLAS_SHA256SUMS.txt":
            continue
        rel = p.relative_to(atlas_dir).as_posix()
        digest = sha256_file(p)
        entry = {"file": rel, "bytes": p.stat().st_size, "sha256": digest}

        if p.suffix.lower() in (".html", ".json"):
            txt = p.read_text(encoding="utf-8", errors="replace")
            if p.suffix.lower() == ".html":
                ext_urls = re.findall(r"https?://", txt, re.I)
                stray_v59 = re.findall(r"v5\.9(?:\.1)?|v591", txt, re.I)
                cites = re.findall(r"\[cite:", txt)
                entry["external_urls"] = len(ext_urls)
                entry["stray_v59_hits"] = len(stray_v59)
                if ext_urls:
                    failures.append(f"{rel}: {len(ext_urls)} external URL(s) found")
                if stray_v59:
                    failures.append(f"{rel}: stray v5.9/v591 string(s) found ({stray_v59[:5]})")
                if cites:
                    failures.append(f"{rel}: citation tag artifact found")
                if "dashboard" in p.name.lower():
                    failures.append(f"{rel}: private dashboard HTML found in public atlas/ directory!")

            for lit in RETIRED_LITERALS:
                if lit in txt:
                    failures.append(f"{rel}: retired constant '{lit}'")
            for label, rx in PII_PATTERNS:
                if rx.search(txt):
                    failures.append(f"{rel}: PII/path pattern '{label}'")
            for term in pii_terms:
                if term and term.lower() in txt.lower():
                    failures.append(f"{rel}: custom PII term hit")

        report_files.append(entry)

    if args.write_sums:
        sums_lines = [f"{r['sha256']}  {r['file']}" for r in report_files]
        (atlas_dir / "ATLAS_SHA256SUMS.txt").write_text("\n".join(sums_lines) + "\n", encoding="utf-8", newline="\n")

    print(json.dumps({
        "atlas_dir": str(atlas_dir),
        "desktop_atlases": desktop_candidates,
        "mobile_atlases": mobile_candidates,
        "files_audited": len(report_files),
        "failures": failures,
        "status": "PASS: AIR-GAPPED & 0 PII" if not failures else "FAIL",
    }, indent=2))

    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
