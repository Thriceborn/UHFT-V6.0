#!/usr/bin/env python3
"""UHFT v6.0 — Air-Gapped Mobile Crystal Atlas Builder (with Pinch-Zoom & Full-Screen).

Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
License: CC0-1.0 / MIT
"""
from __future__ import annotations

import argparse
import hashlib
import pathlib
import re
import sys

MOBILE_CSS = r"""
/* === UHFT v6.0 MOBILE CRYSTAL RESPONSIVE OVERRIDES (0 EXTERNAL URLS · AIR-GAPPED) === */
:root { --mob-dock-h: 54px; }
body.uhft-mobile-edition .topbar {
  top: max(6px, env(safe-area-inset-top));
  left: 6px; right: 6px; padding: 6px 8px; gap: 5px;
  flex-direction: column; align-items: stretch;
}
body.uhft-mobile-edition .brand {
  justify-content: flex-start; gap: 7px; width: 100%;
}
body.uhft-mobile-edition .brand-title { font-size: 11px; }
body.uhft-mobile-edition .brand-sub { font-size: 8.2px; }
#mobTopFull {
  margin-left: auto; flex: 0 0 auto;
  display: inline-flex; align-items: center; gap: 4px;
  padding: 4px 8px; border-radius: 7px;
  background: rgba(16, 185, 129, 0.16); color: #10b981;
  border: 1px solid rgba(16, 185, 129, 0.48);
  font-size: 10px; font-weight: 700;
  font-family: system-ui, -apple-system, sans-serif;
  touch-action: manipulation; cursor: pointer;
}
#mobTopFull:active { background: rgba(16, 185, 129, 0.30); }
body.uhft-mobile-edition #scalePills {
  flex-wrap: nowrap; overflow-x: auto; -webkit-overflow-scrolling: touch;
  padding-bottom: 2px; scrollbar-width: none;
}
body.uhft-mobile-edition #scalePills::-webkit-scrollbar { display: none; }
body.uhft-mobile-edition #scalePills .pill { padding: 5px 10px; font-size: 10.5px; flex: 0 0 auto; }
body.uhft-mobile-edition #camPills { display: none !important; }
body.uhft-mobile-edition .status-bar {
  bottom: calc(var(--mob-dock-h) + max(10px, env(safe-area-inset-bottom)));
  left: 8px; right: 54px; font-size: 8.8px; gap: 6px; justify-content: space-between;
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
  display: flex; align-items: center; justify-content: space-between; gap: 4px;
  padding: 5px 6px; border-radius: 14px;
  background: rgba(6, 12, 26, 0.94);
  backdrop-filter: blur(14px); -webkit-backdrop-filter: blur(14px);
  border: 1px solid rgba(56, 189, 248, 0.38);
  box-shadow: 0 10px 30px rgba(0, 0, 0, 0.72);
  transition: opacity 0.2s ease, transform 0.2s ease;
}
.mob-btn {
  flex: 1; height: 100%; border-radius: 10px;
  border: 1px solid rgba(148, 163, 184, 0.24);
  background: rgba(15, 23, 42, 0.88);
  color: #e2e8f0; font-size: 10px; font-weight: 700;
  font-family: system-ui, -apple-system, sans-serif;
  cursor: pointer; display: flex; align-items: center; justify-content: center;
  padding: 0 3px; white-space: nowrap; touch-action: manipulation;
}
.mob-btn.active {
  background: rgba(56, 189, 248, 0.24);
  color: #38bdf8; border-color: #38bdf8;
}
.mob-btn-gold { color: #f59e0b; border-color: rgba(245, 158, 11, 0.45); }
.mob-btn-violet { color: #c084fc; border-color: rgba(168, 85, 247, 0.45); }
.mob-btn-em { color: #10b981; border-color: rgba(16, 185, 129, 0.48); }
#mobZoomPill {
  position: fixed; right: 10px;
  bottom: calc(var(--mob-dock-h) + max(44px, env(safe-area-inset-bottom, 0px) + 36px));
  z-index: 39; display: flex; flex-direction: column; gap: 6px;
  transition: bottom 0.2s ease;
}
#mobZoomPill button {
  width: 38px; height: 38px; border-radius: 11px;
  background: rgba(6, 12, 26, 0.88); color: #e2e8f0;
  border: 1px solid rgba(56, 189, 248, 0.42);
  font-size: 20px; font-weight: 700; line-height: 1;
  display: flex; align-items: center; justify-content: center;
  backdrop-filter: blur(10px); -webkit-backdrop-filter: blur(10px);
  box-shadow: 0 6px 18px rgba(0, 0, 0, 0.55);
  touch-action: manipulation; cursor: pointer;
}
#mobZoomPill button:active { background: rgba(56, 189, 248, 0.28); color: #38bdf8; }
#mobExitFull {
  position: fixed;
  top: max(10px, env(safe-area-inset-top, 0px));
  right: 10px; z-index: 54;
  display: none; align-items: center; gap: 4px;
  padding: 7px 12px; border-radius: 999px;
  background: rgba(6, 12, 26, 0.90); color: #f59e0b;
  border: 1px solid rgba(245, 158, 11, 0.58);
  font-size: 11px; font-weight: 700;
  font-family: system-ui, -apple-system, sans-serif;
  backdrop-filter: blur(12px); -webkit-backdrop-filter: blur(12px);
  box-shadow: 0 8px 24px rgba(0, 0, 0, 0.65);
  touch-action: manipulation; cursor: pointer;
}
body.mob-fullscreen #mobExitFull { display: inline-flex; }
body.mob-fullscreen .topbar,
body.mob-fullscreen #mobDock,
body.mob-fullscreen #mobBackdrop,
body.mob-fullscreen .status-bar,
body.mob-fullscreen .panel {
  opacity: 0 !important;
  pointer-events: none !important;
}
body.mob-fullscreen #mobZoomPill {
  bottom: calc(52px + max(8px, env(safe-area-inset-bottom, 0px)));
}
body.uhft-mobile-edition #cinemaBar {
  bottom: max(10px, env(safe-area-inset-bottom, 0px));
  max-width: calc(100vw - 16px);
  flex-wrap: nowrap; overflow-x: auto; -webkit-overflow-scrolling: touch;
  scrollbar-width: none; z-index: 52;
}
body.uhft-mobile-edition #cinemaBar::-webkit-scrollbar { display: none; }
/* === END MOBILE CRYSTAL OVERRIDES === */
"""

MOBILE_DOCK_HTML = r"""
<!-- UHFT v6.0 Mobile Crystal Slide-Over Backdrop, Full-Screen Exit & Bottom Dock -->
<div id="mobBackdrop" aria-hidden="true"></div>
<button type="button" id="mobExitFull" aria-label="Exit Full Screen">&times; Exit Full</button>
<nav id="mobDock" aria-label="Mobile Atlas Controls">
  <button type="button" class="mob-btn" id="mobBtnLeft">Layers</button>
  <button type="button" class="mob-btn" id="mobBtnRight">Physics</button>
  <button type="button" class="mob-btn mob-btn-violet" id="mobBtnC26">C26</button>
  <button type="button" class="mob-btn mob-btn-gold" id="mobBtnTour">Tour</button>
  <button type="button" class="mob-btn" id="mobBtnReset">Reset</button>
  <button type="button" class="mob-btn mob-btn-em" id="mobBtnFull">Full</button>
</nav>
"""

PINCH_TEMPLATE = r"""(function () {
  if (window.__uhftAtlasPinchV2) return;
  window.__uhftAtlasPinchV2 = __STEP_WHEEL__;

  var atlas = document.getElementById("atlasCanvas");
  if (!atlas) return;
  atlas.style.touchAction = "none";

  var STEP_WHEEL = true;
  var hasStateZoom = (typeof state === "object" && state !== null && typeof state.zoom === "number");
  var wheelTarget = atlas;
  var wheelWorks = false;
  var zoomInIncreases = true;

  function makeWheel(dy, cx, cy) {
    return new WheelEvent("wheel", {
      deltaY: dy, deltaMode: 0,
      clientX: cx, clientY: cy,
      bubbles: true, cancelable: true
    });
  }

  if (hasStateZoom) {
    var z0 = state.zoom;
    atlas.dispatchEvent(makeWheel(-100, 180, 320));
    if (Math.abs(state.zoom - z0) > 1e-9) {
      wheelWorks = true;
      wheelTarget = atlas;
      zoomInIncreases = (state.zoom > z0);
      state.zoom = z0;
    } else {
      window.dispatchEvent(makeWheel(-100, 180, 320));
      if (Math.abs(state.zoom - z0) > 1e-9) {
        wheelWorks = true;
        wheelTarget = window;
        zoomInIncreases = (state.zoom > z0);
        state.zoom = z0;
      }
    }
  }

  var pinchActive = false;
  var pinchDist = 0;
  var logAcc = 0;
  var guardUntil = 0;
  var activePtrs = {};
  var ptrCount = 0;

  function cancelOrbitDrag() {
    var upMouse = new MouseEvent("mouseup", { bubbles: true, cancelable: true });
    upMouse.__uhftSynth = true;
    atlas.dispatchEvent(upMouse);
    if (window.PointerEvent) {
      Object.keys(activePtrs).forEach(function (pid) {
        var upPtr = new PointerEvent("pointerup", {
          pointerId: Number(pid), pointerType: "touch", isPrimary: true,
          bubbles: true, cancelable: true
        });
        upPtr.__uhftSynth = true;
        atlas.dispatchEvent(upPtr);
      });
    }
  }

  function applyZoomRatio(ratio, cx, cy) {
    if (!isFinite(ratio) || ratio <= 0 || Math.abs(ratio - 1) < 0.0005) return;
    if (STEP_WHEEL) {
      logAcc += Math.log(ratio);
      var stepThresh = 0.065;
      while (Math.abs(logAcc) >= stepThresh) {
        var dir = logAcc > 0 ? -1 : 1;
        wheelTarget.dispatchEvent(makeWheel(dir * 120, cx, cy));
        logAcc += dir * stepThresh;
      }
      if (hasStateZoom && !wheelWorks) {
        var mStep = zoomInIncreases ? ratio : (1 / ratio);
        state.zoom = Math.max(0.15, Math.min(22.0, state.zoom * mStep));
      }
    } else {
      var dy = -Math.log(ratio) * 900.0;
      wheelTarget.dispatchEvent(makeWheel(dy, cx, cy));
      if (hasStateZoom && !wheelWorks) {
        var mult = zoomInIncreases ? ratio : (1 / ratio);
        state.zoom = Math.max(0.15, Math.min(22.0, state.zoom * mult));
      }
    }
  }

  window.__uhftZoomStep = function (dy) {
    var r = atlas.getBoundingClientRect();
    var cx = r.left + r.width * 0.5;
    var cy = r.top + r.height * 0.5;
    wheelTarget.dispatchEvent(makeWheel(dy, cx, cy));
    if (hasStateZoom && !wheelWorks) {
      var ratio = dy < 0 ? 1.18 : (1 / 1.18);
      var mult = zoomInIncreases ? ratio : (1 / ratio);
      state.zoom = Math.max(0.15, Math.min(22.0, state.zoom * mult));
    }
  };

  ["gesturestart", "gesturechange", "gestureend"].forEach(function (ev) {
    atlas.addEventListener(ev, function (e) { e.preventDefault(); }, { passive: false });
  });

  window.addEventListener("pointerdown", function (e) {
    if (e.__uhftSynth || e.pointerType !== "touch") return;
    if (e.target === atlas || ptrCount > 0) {
      activePtrs[e.pointerId] = true;
      ptrCount = Object.keys(activePtrs).length;
      if (ptrCount >= 2) {
        cancelOrbitDrag();
        e.preventDefault();
        e.stopImmediatePropagation();
      }
    }
  }, { passive: false, capture: true });

  window.addEventListener("pointermove", function (e) {
    if (e.__uhftSynth || e.pointerType !== "touch") return;
    if (pinchActive || ptrCount >= 2 || performance.now() < guardUntil) {
      e.preventDefault();
      e.stopImmediatePropagation();
    }
  }, { passive: false, capture: true });

  function clearPtr(e) {
    if (e.__uhftSynth) return;
    if (activePtrs[e.pointerId]) {
      delete activePtrs[e.pointerId];
      ptrCount = Object.keys(activePtrs).length;
    }
    if (pinchActive || performance.now() < guardUntil) {
      e.stopImmediatePropagation();
    }
  }
  window.addEventListener("pointerup", clearPtr, { capture: true });
  window.addEventListener("pointercancel", clearPtr, { capture: true });

  window.addEventListener("touchstart", function (e) {
    var onAtlas = (e.target === atlas) || pinchActive || ptrCount > 0;
    if (onAtlas && e.touches.length >= 2) {
      pinchActive = true;
      pinchDist = Math.hypot(
        e.touches[1].clientX - e.touches[0].clientX,
        e.touches[1].clientY - e.touches[0].clientY
      );
      logAcc = 0;
      cancelOrbitDrag();
      e.preventDefault();
      e.stopImmediatePropagation();
    }
  }, { passive: false, capture: true });

  window.addEventListener("touchmove", function (e) {
    if (pinchActive && e.touches.length >= 2) {
      e.preventDefault();
      e.stopImmediatePropagation();
      var d = Math.hypot(
        e.touches[1].clientX - e.touches[0].clientX,
        e.touches[1].clientY - e.touches[0].clientY
      );
      if (pinchDist > 6 && d > 6) {
        var mx = (e.touches[0].clientX + e.touches[1].clientX) * 0.5;
        var my = (e.touches[0].clientY + e.touches[1].clientY) * 0.5;
        applyZoomRatio(d / pinchDist, mx, my);
      }
      pinchDist = d;
    } else if (pinchActive || performance.now() < guardUntil) {
      e.preventDefault();
      e.stopImmediatePropagation();
    }
  }, { passive: false, capture: true });

  function endPinch(e) {
    if (e.touches.length === 0) {
      activePtrs = {};
      ptrCount = 0;
    }
    if (pinchActive && e.touches.length < 2) {
      pinchActive = false;
      pinchDist = 0;
      logAcc = 0;
      guardUntil = performance.now() + 160;
      cancelOrbitDrag();
      e.stopImmediatePropagation();
    }
  }
  window.addEventListener("touchend", endPinch, { passive: false, capture: true });
  window.addEventListener("touchcancel", endPinch, { passive: false, capture: true });

  window.addEventListener("click", function (e) {
    if (performance.now() < guardUntil && e.target === atlas) {
      e.preventDefault();
      e.stopImmediatePropagation();
    }
  }, { capture: true });
})();"""

MOBILE_JS = r"""
/* === UHFT v6.0 MOBILE CRYSTAL TOUCH, PINCH-ZOOM & FULL-SCREEN CONTROLLER === */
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
  var btnFullDock = document.getElementById("mobBtnFull");
  var btnExitFull = document.getElementById("mobExitFull");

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

  // Floating +/- thumb zoom controls
  if (!document.getElementById("mobZoomPill")) {
    var zp = document.createElement("div");
    zp.id = "mobZoomPill";
    zp.innerHTML = '<button type="button" id="mobZoomIn" aria-label="Zoom in">+</button>'
                 + '<button type="button" id="mobZoomOut" aria-label="Zoom out">&minus;</button>';
    document.body.appendChild(zp);
    document.getElementById("mobZoomIn").addEventListener("click", function () {
      if (window.__uhftZoomStep) window.__uhftZoomStep(-140);
    });
    document.getElementById("mobZoomOut").addEventListener("click", function () {
      if (window.__uhftZoomStep) window.__uhftZoomStep(140);
    });
  }

  // Full-Screen Controller (Hardware Fullscreen API + iOS Safari HUD-free fallback)
  var topbar = document.querySelector(".topbar");
  var brand = document.querySelector(".topbar .brand");
  var origCinema = document.getElementById("btnCinema");
  var cinemaBar = document.getElementById("cinemaBar");
  var fsIcon = '<svg width="11" height="11" viewBox="0 0 12 12" fill="none" stroke="currentColor" stroke-width="1.8" aria-hidden="true"><path d="M1.5 4.5v-3h3M7.5 1.5h3v3M10.5 7.5v3h-3M4.5 10.5h-3v-3"/></svg>';

  if (brand && !document.getElementById("mobTopFull")) {
    var tf = document.createElement("button");
    tf.type = "button";
    tf.id = "mobTopFull";
    tf.innerHTML = fsIcon + "<span>Full</span>";
    brand.appendChild(tf);
    tf.addEventListener("click", enterMobFull);
  }

  function triggerResize() {
    window.dispatchEvent(new Event("resize"));
    setTimeout(function () { window.dispatchEvent(new Event("resize")); }, 120);
    setTimeout(function () { window.dispatchEvent(new Event("resize")); }, 320);
  }

  function enterMobFull() {
    closeDrawers();
    document.body.classList.add("mob-fullscreen");
    if (topbar && !topbar.classList.contains("cinema-hide")) {
      if (origCinema) {
        origCinema.click();
      } else {
        topbar.classList.add("cinema-hide");
        if (cinemaBar) cinemaBar.classList.add("show");
      }
    }
    var docEl = document.documentElement;
    try {
      if (!document.fullscreenElement && !document.webkitFullscreenElement) {
        if (docEl.requestFullscreen) {
          var p = docEl.requestFullscreen({ navigationUI: "hide" });
          if (p && p.catch) p.catch(function () {});
        } else if (docEl.webkitRequestFullscreen) {
          docEl.webkitRequestFullscreen();
        }
      }
    } catch (_) {}
    triggerResize();
  }

  function exitMobFull() {
    document.body.classList.remove("mob-fullscreen");
    if (topbar && topbar.classList.contains("cinema-hide")) {
      if (origCinema) {
        origCinema.click();
      } else {
        topbar.classList.remove("cinema-hide");
        if (cinemaBar) cinemaBar.classList.remove("show");
      }
    }
    try {
      if (document.fullscreenElement && document.exitFullscreen) {
        var p = document.exitFullscreen();
        if (p && p.catch) p.catch(function () {});
      } else if (document.webkitFullscreenElement && document.webkitExitFullscreen) {
        document.webkitExitFullscreen();
      }
    } catch (_) {}
    triggerResize();
  }

  if (btnFullDock) btnFullDock.addEventListener("click", enterMobFull);
  if (btnExitFull) btnExitFull.addEventListener("click", exitMobFull);

  if (topbar && window.MutationObserver) {
    new MutationObserver(function () {
      var isCin = topbar.classList.contains("cinema-hide");
      document.body.classList.toggle("mob-fullscreen", isCin);
      triggerResize();
    }).observe(topbar, { attributes: true, attributeFilter: ["class"] });
  }

  function onFsChange() {
    var active = !!(document.fullscreenElement || document.webkitFullscreenElement);
    if (!active && document.body.classList.contains("mob-fullscreen")) {
      exitMobFull();
    }
    triggerResize();
  }
  document.addEventListener("fullscreenchange", onFsChange);
  document.addEventListener("webkitfullscreenchange", onFsChange);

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
    m_wh = re.search(r'addEventListener\(\s*["\']wheel["\'][\s\S]{0,450}', html)
    step_flag = "true" if (m_wh and re.search(r'deltaY\s*[<>]=?\s*0\s*\?', m_wh.group(0))) else "false"
    pinch_js = PINCH_TEMPLATE.replace("__STEP_WHEEL__", step_flag)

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
    html = re.sub(r"(starBudgetIdx\s*:\s*)1(\s*,)", r"\g<1>0\2", html, count=1)

    assert "</style>" in html, "Missing </style> tag in Desktop Atlas"
    html = html.replace("</style>", MOBILE_CSS + "\n</style>", 1)

    assert "</body>" in html, "Missing </body> tag in Desktop Atlas"
    inject_block = MOBILE_DOCK_HTML + "\n<script>\n" + pinch_js + "\n" + MOBILE_JS + "\n</script>\n</body>"
    html = html.replace("</body>", inject_block, 1)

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
