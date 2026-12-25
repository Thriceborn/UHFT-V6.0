#!/usr/bin/env python3
"""UHFT v6.0 — Air-Gapped Mobile Public Crystal Atlas Builder (from Desktop v6.0 HTML).

Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
License: CC0-1.0 / MIT
Run:
  python -W error scripts/build_mobile_atlas_from_desktop.py \
    --src atlas/UHFT_v6.0_Holographic_Atlas_v76_PUBLIC_CRYSTAL_AIRGAPPED.html \
    --dst atlas/UHFT_v6.0_Holographic_Atlas_v76_MOBILE_AIRGAPPED.html
"""
from __future__ import annotations

import argparse
import hashlib
import pathlib
import re
import sys

MOBILE_CSS = """
/* === UHFT v6.0 MOBILE CRYSTAL RESPONSIVE OVERRIDES (0 EXTERNAL URLS · AIR-GAPPED) === */
:root { --mob-dock-h: 54px; }
body.uhft-mobile-edition .topbar {
  top: max(6px, env(safe-area-inset-top));
  left: 6px; right: 6px; padding: 6px 8px; gap: 5px;
  flex-direction: column; align-items: stretch;
}
body.uhft-mobile-edition .brand { justify-content: space-between; }
body.uhft-mobile-edition .brand-title { font-size: 11px; }
body.uhft-mobile-edition .brand-sub { font-size: 8.2px; }
body.uhft-mobile-edition #scalePills {
  flex-wrap: nowrap; overflow-x: auto; -webkit-overflow-scrolling: touch;
  padding-bottom: 2px; scrollbar-width: none;
}
body.uhft-mobile-edition #scalePills::-webkit-scrollbar { display: none; }
body.uhft-mobile-edition #scalePills .pill { padding: 5px 10px; font-size: 10.5px; flex: 0 0 auto; }
body.uhft-mobile-edition #camPills { display: none !important; }
body.uhft-mobile-edition .status-bar {
  bottom: calc(var(--mob-dock-h) + max(10px, env(safe-area-inset-bottom)));
  left: 8px; right: 8px; font-size: 8.8px; gap: 6px; justify-content: space-between;
}
body.uhft-mobile-edition .panel,
body.uhft-mobile-edition .panel-left,
body.uhft-mobile-edition .panel-right {
  display: flex !important;
  position: fixed !important;
  left: 8px !important; right: 8px !important;
  top: auto !important;
  bottom: calc(var(--mob-dock-h) + max(12px, env(safe-area-inset-bottom))) !important;
  width: auto !important;
  max-height: 62vh !important;
  z-index: 42 !important;
  border-radius: 14px !important;
  transform: translateY(120%) !important;
  opacity: 0 !important;
  pointer-events: none !important;
  transition: transform 0.22s ease, opacity 0.2s ease !important;
}
body.uhft-mobile-edition .panel.mob-open {
  transform: translateY(0) !important;
  opacity: 1 !important;
  pointer-events: auto !important;
}
body.uhft-mobile-edition .panel-body { display: flex !important; }
body.uhft-mobile-edition .chk { font-size: 11.5px; padding: 3px 0; }
body.uhft-mobile-edition .chk input { width: 16px; height: 16px; }
body.uhft-mobile-edition input[type="range"] { height: 22px; }
body.uhft-mobile-edition .btn { padding: 7px 10px; font-size: 11px; }
body.uhft-mobile-edition #tourCard {
  bottom: calc(var(--mob-dock-h) + max(14px, env(safe-area-inset-bottom)));
  width: calc(100vw - 16px);
}
#mobBackdrop {
  position: fixed; inset: 0; z-index: 40;
  background: rgba(2, 5, 14, 0.52);
  display: none;
}
#mobBackdrop.show { display: block; }
#mobDock {
  position: fixed;
  left: 8px; right: 8px;
  bottom: max(6px, env(safe-area-inset-bottom));
  height: var(--mob-dock-h);
  z-index: 46;
  display: flex; align-items: center; justify-content: space-between; gap: 5px;
  padding: 5px 6px; border-radius: 14px;
  background: rgba(6, 12, 26, 0.94);
  backdrop-filter: blur(14px);
  border: 1px solid rgba(56, 189, 248, 0.38);
  box-shadow: 0 10px 30px rgba(0, 0, 0, 0.72);
}
.mob-btn {
  flex: 1; height: 100%; border-radius: 10px;
  border: 1px solid rgba(148, 163, 184, 0.24);
  background: rgba(15, 23, 42, 0.88);
  color: #e2e8f0; font-size: 10.5px; font-weight: 700;
  font-family: system-ui, -apple-system, sans-serif;
  cursor: pointer; display: flex; align-items: center; justify-content: center;
  padding: 0 4px; white-space: nowrap;
}
.mob-btn.active {
  background: rgba(56, 189, 248, 0.24);
  color: #38bdf8; border-color: #38bdf8;
}
.mob-btn-gold { color: #f59e0b; border-color: rgba(245, 158, 11, 0.45); }
.mob-btn-violet { color: #c084fc; border-color: rgba(168, 85, 247, 0.45); }
/* === END MOBILE CRYSTAL OVERRIDES === */
"""

MOBILE_DOCK_HTML = """
<!-- UHFT v6.0 Mobile Crystal Slide-Over Backdrop & Bottom Dock -->
<div id="mobBackdrop" aria-hidden="true"></div>
<nav id="mobDock" aria-label="Mobile Atlas Controls">
  <button type="button" class="mob-btn" id="mobBtnLeft">Layers</button>
  <button type="button" class="mob-btn" id="mobBtnRight">Physics</button>
  <button type="button" class="mob-btn mob-btn-violet" id="mobBtnC26">C26</button>
  <button type="button" class="mob-btn mob-btn-gold" id="mobBtnTour">Tour</button>
  <button type="button" class="mob-btn" id="mobBtnReset">Reset</button>
</nav>
"""

MOBILE_JS = """
/* === UHFT v6.0 MOBILE CRYSTAL TOUCH & DRAWER CONTROLLER === */
(function () {
  document.body.classList.add("uhft-mobile-edition");

  var leftPanel = document.querySelector(".panel-left");
  var rightPanel = document.querySelector(".panel-right");
  var backdrop = document.getElementById("mobBackdrop");
  var btnL = document.getElementById("mobBtnLeft");
  var btnR = document.getElementById("mobBtnRight");
  var btnC26 = document.getElementById("mobBtnC26");
  var btnTour = document.getElementById("mobBtnTour");
  var btnReset = document.getElementById("mobBtnReset");

  function closeDrawers() {
    if (leftPanel) leftPanel.classList.remove("mob-open");
    if (rightPanel) rightPanel.classList.remove("mob-open");
    if (backdrop) backdrop.classList.remove("show");
    if (btnL) btnL.classList.remove("active");
    if (btnR) btnR.classList.remove("active");
  }

  function toggleDrawer(which) {
    var target = which === "left" ? leftPanel : rightPanel;
    var other = which === "left" ? rightPanel : leftPanel;
    var btn = which === "left" ? btnL : btnR;
    var otherBtn = which === "left" ? btnR : btnL;
    if (!target) return;
    var willOpen = !target.classList.contains("mob-open");
    if (other) other.classList.remove("mob-open");
    if (otherBtn) otherBtn.classList.remove("active");
    target.classList.toggle("mob-open", willOpen);
    if (btn) btn.classList.toggle("active", willOpen);
    if (backdrop) backdrop.classList.toggle("show", willOpen);
  }

  if (btnL) btnL.addEventListener("click", function () { toggleDrawer("left"); });
  if (btnR) btnR.addEventListener("click", function () { toggleDrawer("right"); });
  if (backdrop) backdrop.addEventListener("click", closeDrawers);
  if (btnC26) btnC26.addEventListener("click", function () {
    closeDrawers();
    var orig = document.getElementById("btnC26");
    if (orig) orig.click();
  });
  if (btnTour) btnTour.addEventListener("click", function () {
    closeDrawers();
    var orig = document.getElementById("btnTour");
    if (orig) orig.click();
  });
  if (btnReset) btnReset.addEventListener("click", function () {
    closeDrawers();
    var orig = document.querySelector('#camPills [data-cam="reset"]');
    if (orig) orig.click();
  });

  // Bridge 1-finger touch drag onto the 3D C26(D3h) modal canvas
  var c26 = document.getElementById("c26Canvas");
  if (c26) {
    c26.style.touchAction = "none";
    c26.addEventListener("touchstart", function (e) {
      if (e.touches.length !== 1) return;
      e.preventDefault();
      var t = e.touches[0];
      c26.dispatchEvent(new MouseEvent("mousedown", { clientX: t.clientX, clientY: t.clientY, bubbles: true }));
    }, { passive: false });
    c26.addEventListener("touchmove", function (e) {
      if (e.touches.length !== 1) return;
      e.preventDefault();
      var t = e.touches[0];
      window.dispatchEvent(new MouseEvent("mousemove", { clientX: t.clientX, clientY: t.clientY, bubbles: true }));
    }, { passive: false });
    c26.addEventListener("touchend", function () {
      window.dispatchEvent(new MouseEvent("mouseup", { bubbles: true }));
    });
  }
})();
/* === END MOBILE CRYSTAL CONTROLLER === */
"""


def main() -> int:
    ap = argparse.ArgumentParser(description="Build Air-Gapped Mobile Atlas HTML from verified UHFT v6.0 Desktop Atlas")
    ap.add_argument("--src", required=True, help="Path to Desktop UHFT v6.0 Atlas HTML")
    ap.add_argument("--dst", required=True, help="Output path for Mobile UHFT v6.0 Atlas HTML")
    args = ap.parse_args()

    src = pathlib.Path(args.src).resolve()
    dst = pathlib.Path(args.dst).resolve()
    if not src.is_file():
        print(f"[ERROR] Source Desktop Atlas not found: {src}", file=sys.stderr)
        return 2

    html = src.read_text(encoding="utf-8")

    # 1. Viewport safe-area & Mobile title/header lock
    html = re.sub(
        r'<meta\s+name="viewport"[^>]*>',
        '<meta name="viewport" content="width=device-width, initial-scale=1.0, maximum-scale=1.0, user-scalable=no, viewport-fit=cover" />',
        html,
        count=1,
    )
    html = html.replace(
        "Public Crystal Edition (Ledger v76 · Air-Gapped)</title>",
        "Mobile Crystal Edition (Ledger v76 · Air-Gapped)</title>",
        1,
    )
    html = html.replace(
        '<span style="color:var(--gold);font-weight:600;">Public Crystal</span>',
        '<span style="color:var(--gold);font-weight:600;">Mobile Crystal</span>',
        1,
    )

    # 2. Mobile-safe default GPU star budget (idx 0 instead of 100k default, user can still raise it)
    html = re.sub(r"(starBudgetIdx\s*:\s*)1(\s*,)", r"\g<1>0\2", html, count=1)

    # 3. Inject Mobile CSS before </style>
    assert "</style>" in html, "Missing </style> tag in Desktop Atlas"
    html = html.replace("</style>", MOBILE_CSS + "\n</style>", 1)

    # 4. Inject Mobile Dock & Controller before </body>
    assert "</body>" in html, "Missing </body> tag in Desktop Atlas"
    html = html.replace(
        "</body>",
        MOBILE_DOCK_HTML + "\n<script>\n" + MOBILE_JS + "\n</script>\n</body>",
        1,
    )

    # 5. Verify zero external URLs & zero stray v5.9 strings
    ext_urls = re.findall(r"https?://", html, re.I)
    stray_v59 = re.findall(r"v5\.9(?:\.1)?|v591", html, re.I)
    assert not ext_urls, f"External URLs detected: {ext_urls[:5]}"
    assert not stray_v59, f"Stray v5.9 strings detected: {stray_v59[:5]}"

    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_text(html, encoding="utf-8", newline="\n")
    digest = hashlib.sha256(dst.read_bytes()).hexdigest()
    print(f"[PASS] Built Mobile Atlas: {dst.name} ({dst.stat().st_size:,} B, sha256={digest})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
