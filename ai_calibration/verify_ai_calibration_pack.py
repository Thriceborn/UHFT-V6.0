#!/usr/bin/env python3
"""UHFT v6.0 — Stage 2 AI Calibration, Retired-Constant Blocklist & 0-PII Verifier.

Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
License: MIT OR CC0-1.0
Run: python -W error ai_calibration/verify_ai_calibration_pack.py --root . [--pii-terms-file ...]
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys

RETIRED_LITERALS = [
    "0.4930",
    "0.48586377",
    "3.479e16",
    "1.6e37",
    "v4.12.0",
    "0.330058",
    "0.54870063",
    "7.722124",
    "7.335802",
    "132.976986",
    "0.97500",
]

BLOCKLIST_EXEMPT_FILES = {
    "canonical_parameters.json",
    "verify_ai_calibration_pack.py",
    "verify_atlas_airgap_and_sha256.py",
    "llms.txt",
    "llms-full.txt",
    "README.md",
    "START_HERE.md",
    "NON_CLAIMS_AND_FALSIFICATION.md",
    "04_AI_AGENT_CALIBRATION_BRIEF.md",
    "compile_uhft_v60_lean_release.py",
    "UHFT_v6.0_LEAN4_FULL_MANIFEST.json",
}

PII_PATTERNS = [
    ("windows_user_path", re.compile(r"[A-Za-z]:\\Users\\[^\s\"'`]+", re.I)),
    ("msys_user_path", re.compile(r"/[a-z]/Users/[^\s\"'`]+", re.I)),
    ("linux_home_path", re.compile(r"/home/[a-zA-Z0-9._-]+/", re.I)),
    ("macos_user_path", re.compile(r"/Users/[a-zA-Z0-9._-]+/", re.I)),
    ("windows_host_tag", re.compile(r"\bDESKTOP-[A-Z0-9]{5,}\b")),
    ("personal_email", re.compile(r"\b[A-Za-z0-9._%+-]+@(?:gmail|outlook|hotmail|yahoo|icloud|protonmail|proton)\.[A-Za-z]{2,}\b", re.I)),
]

TEXT_EXTS = {
    ".md", ".json", ".txt", ".yml", ".yaml", ".cff", ".toml",
    ".py", ".sh", ".html", ".svg", ".cir", ".csv", ".lean",
}


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify UHFT v6.0 AI Calibration JSON, Blocklist & 0-PII Hygiene")
    ap.add_argument("--root", default=".", help="Release root directory to audit")
    ap.add_argument("--pii-terms-file", default="", help="Optional newline-delimited offline PII terms file")
    args = ap.parse_args()

    root = pathlib.Path(args.root).resolve()
    canon_path = root / "ai_calibration" / "canonical_parameters.json"
    if not canon_path.is_file():
        print(f"[FAIL] Missing {canon_path}", file=sys.stderr)
        return 1

    data = json.loads(canon_path.read_text(encoding="utf-8"))
    lv = data["lean_verification"]
    cc = data["canonical_constants"]

    assert data["framework_version"] == "UHFT v6.0", f"Unexpected framework_version: {data['framework_version']}"
    assert data["ledger_version"] == "v76", f"Unexpected ledger_version: {data['ledger_version']}"
    assert lv["active_modules"] == 726 and lv["theorems"] == 12015
    assert lv["audited_tier_i_modules"] == 364 and lv["audited_tier_i_theorems"] == 4836
    assert lv["track_and_frontier_subtotal_modules"] == 362 and lv["track_and_frontier_subtotal_theorems"] == 7179
    assert lv["sorry_ax"] == 0 and lv["custom_axioms"] == 0 and lv["native_decide"] == 0
    assert abs(cc["nu1_26"] - 0.48586307) < 1e-12
    assert abs(cc["t_crit_sextic"] - 0.54870090) < 1e-12

    pii_terms: list[str] = []
    if args.pii_terms_file:
        pf = pathlib.Path(args.pii_terms_file).expanduser().resolve()
        if not pf.is_file():
            print(f"[ERROR] --pii-terms-file not found: {pf}", file=sys.stderr)
            return 2
        pii_terms = [ln.strip() for ln in pf.read_text(encoding="utf-8").splitlines() if ln.strip() and not ln.startswith("#")]

    pii_hits = []
    retired_hits = []
    scanned = 0

    for p in sorted(root.rglob("*")):
        if not p.is_file() or p.suffix.lower() not in TEXT_EXTS:
            continue
        if ".git" in p.parts:
            continue
        scanned += 1
        rel = p.relative_to(root).as_posix()
        txt = p.read_text(encoding="utf-8", errors="replace")

        for label, rx in PII_PATTERNS:
            for m in rx.finditer(txt):
                pii_hits.append((rel, label, m.group(0)[:60]))
        for term in pii_terms:
            if term and term.lower() in txt.lower():
                pii_hits.append((rel, "custom_pii_term", "[REDACTED]"))

        if p.name not in BLOCKLIST_EXEMPT_FILES and not rel.startswith(("UHFT/", "baseline/")):
            for lit in RETIRED_LITERALS:
                if lit in txt:
                    retired_hits.append((rel, lit))

    print(json.dumps({
        "root": str(root),
        "framework_version": data["framework_version"],
        "ledger_version": data["ledger_version"],
        "ledger_totals": f"{lv['active_modules']} / {lv['theorems']}",
        "files_scanned": scanned,
        "pii_hits": len(pii_hits),
        "retired_literal_hits_non_lean": len(retired_hits),
        "status": "PASS" if (not pii_hits and not retired_hits) else "FAIL",
    }, indent=2))

    if pii_hits:
        print("[FAIL] PII / local path leaks detected:", file=sys.stderr)
        for h in pii_hits[:20]:
            print("  *", h, file=sys.stderr)
        return 1
    if retired_hits:
        print("[FAIL] Retired constants detected in docs/atlas/hardware:", file=sys.stderr)
        for h in retired_hits[:20]:
            print("  *", h, file=sys.stderr)
        return 1
    print("[PASS] AI Calibration Pack, Blocklist & 0-PII Gate 100% CLEAN.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
