#!/usr/bin/env python3
"""UHFT v6.0 — Single-Pass Stage 2 Audit, Mobile Atlas Build, Master SHA256SUMS.txt & Release Archiver.

Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
License: MIT OR CC0-1.0
Run from anywhere:
  python -W error ~/FINAL_RELEASE/scripts/stage2_3_master_seal.py --root ~/FINAL_RELEASE [--pii-terms-file ...]
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import pathlib
import subprocess
import sys
import tarfile
import zipfile

FIXED_MTIME = 1798156800  # 2026-12-25T00:00:00Z
FIXED_ZIP_DT = (2026, 12, 25, 0, 0, 0)


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def write_master_sha256sums(root: pathlib.Path) -> tuple[pathlib.Path, int]:
    sums_path = root / "SHA256SUMS.txt"
    lines: list[str] = []
    for p in sorted(root.rglob("*")):
        if not p.is_file() or p.name in ("SHA256SUMS.txt", "ATLAS_SHA256SUMS.txt"):
            continue
        if ".git" in p.parts:
            continue
        rel = p.relative_to(root).as_posix()
        lines.append(f"{sha256_file(p)}  {rel}")
    sums_path.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")

    # Immediately re-verify every entry
    for ln in lines:
        expected, rel = ln.split("  ", 1)
        actual = sha256_file(root / rel)
        assert actual == expected, f"Hash mismatch on {rel}"
    return sums_path, len(lines)


def build_archives(root: pathlib.Path, out_base: pathlib.Path) -> tuple[pathlib.Path, pathlib.Path]:
    tar_path = out_base.parent / f"{out_base.name}.tar.gz"
    zip_path = out_base.parent / f"{out_base.name}.zip"
    top_name = "UHFT_v6.0_FINAL_RELEASE"
    files = sorted(p for p in root.rglob("*") if p.is_file() and ".git" not in p.parts)

    with open(tar_path, "wb") as raw_f:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw_f, mtime=0) as gz:
            with tarfile.open(fileobj=gz, mode="w", format=tarfile.PAX_FORMAT) as tf:
                for p in files:
                    rel = f"{top_name}/{p.relative_to(root).as_posix()}"
                    data = p.read_bytes()
                    ti = tarfile.TarInfo(name=rel)
                    ti.size = len(data)
                    ti.mtime = FIXED_MTIME
                    ti.uid = ti.gid = 0
                    ti.uname = ti.gname = "goldenshadow"
                    ti.mode = 0o755 if p.suffix in (".sh", ".py") else 0o644
                    tf.addfile(ti, io.BytesIO(data))

    with zipfile.ZipFile(zip_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for p in files:
            rel = f"{top_name}/{p.relative_to(root).as_posix()}"
            zi = zipfile.ZipInfo(filename=rel, date_time=FIXED_ZIP_DT)
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = (0o755 if p.suffix in (".sh", ".py") else 0o644) << 16
            zf.writestr(zi, p.read_bytes())

    return tar_path, zip_path


def main() -> int:
    ap = argparse.ArgumentParser(description="UHFT v6.0 Stage 2+3 Master Seal & Archive Builder")
    ap.add_argument("--root", default=".", help="Path to ~/FINAL_RELEASE")
    ap.add_argument("--pii-terms-file", default="", help="Optional offline PII terms file")
    args = ap.parse_args()

    root = pathlib.Path(args.root).expanduser().resolve()
    atlas_dir = root / "atlas"
    desktop = atlas_dir / "UHFT_v6.0_Holographic_Atlas_v76_PUBLIC_CRYSTAL_AIRGAPPED.html"
    mobile = atlas_dir / "UHFT_v6.0_Holographic_Atlas_v76_MOBILE_AIRGAPPED.html"

    print("=== UHFT v6.0 MASTER STAGE 2 & STAGE 3 SEAL PIPELINE ===")
    print(f"Release Root: {root}")

    # 1. Build Mobile Atlas from verified Desktop Atlas
    if desktop.is_file():
        subprocess.run(
            [sys.executable, "-W", "error", str(root / "scripts" / "build_mobile_atlas_from_desktop.py"),
             "--src", str(desktop), "--dst", str(mobile)],
            check=True,
        )
    else:
        print(f"[ERROR] Desktop Atlas missing: {desktop}", file=sys.stderr)
        return 2

    # 2. Verify Air-Gap & Sync atlas/index.html links
    atlas_cmd = [
        sys.executable, "-W", "error", str(root / "scripts" / "verify_atlas_airgap_and_sha256.py"),
        "--dir", str(atlas_dir), "--sync-index",
    ]
    if args.pii_terms_file:
        atlas_cmd += ["--pii-terms-file", args.pii_terms_file]
    subprocess.run(atlas_cmd, check=True)

    # 3. Run Canonical Quickstart & AI Calibration / 0-PII / Blocklist Gate
    subprocess.run([sys.executable, "-W", "error", str(root / "scripts" / "uhft_quickstart.py")], check=True)
    cal_cmd = [
        sys.executable, "-W", "error", str(root / "ai_calibration" / "verify_ai_calibration_pack.py"),
        "--root", str(root),
    ]
    if args.pii_terms_file:
        cal_cmd += ["--pii-terms-file", args.pii_terms_file]
    subprocess.run(cal_cmd, check=True)

    # 4. Generate Master SHA256SUMS.txt LAST & independently verify every single entry
    sums_path, count = write_master_sha256sums(root)
    print(f"\n[SEAL] Master SHA256SUMS.txt locked & verified: {count}/{count} files 100% CLEAN!")

    # 5. Build final deterministic .tar.gz and .zip archives beside root
    archive_base = root.parent / "UHFT_v6.0_COMPLETE_RELEASE_LEDGER_v76"
    tar_path, zip_path = build_archives(root, archive_base)

    print("\n=== COMPLETE UHFT v6.0 RELEASE SEALED & READY FOR GOLDEN SHADOW / OTS ===")
    print(f"Folder     : {root}")
    print(f"SHA256SUMS : {sums_path} | sha256={sha256_file(sums_path)}")
    print(f"TAR.GZ     : {tar_path} | {tar_path.stat().st_size:,} B | sha256={sha256_file(tar_path)}")
    print(f"ZIP        : {zip_path} | {zip_path.stat().st_size:,} B | sha256={sha256_file(zip_path)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
