# START HERE — 30-Second Role Router & Skeptic's FAQ (UHFT v6.0 · Ledger v76)

**Author:** Golden Shadow (Hallelujah Protocol v2.0 — 0 PII) · **Release Date:** December 25, 2026

---

## 1. Choose Your Door (30-Second Router)

| If you are a... | Start with these 2 files | What you can verify in < 5 minutes |
| :--- | :--- | :--- |
| **1. Lean 4 Auditor / Mathematician** | `docs/briefs/01_LEAN4_AUDIT_BRIEF.md` + `README.md` | Compile `UHFT/CoreAudit/*` & `UHFT/CoreAuditNext13/*` on Lean `v4.37.0-rc2`; confirm `0 sorryAx`, `0` custom axioms, standard axioms only across `726` active modules / `12,015` theorems. |
| **2. RF / Hardware Engineer / Patent Examiner** | `docs/briefs/02_CLASSICAL_HARDWARE_PRIOR_ART_BRIEF.md` + `docs/td_commons/TD01`–`TD08` | Inspect `38` strictly classical device specs (Embodiments `1A–34`), `20` runnable LTspice/ngspice `.cir` decks, BOM CSV, and `FIG_01–FIG_10.svg` under CERN-OHL-P-2.0. |
| **3. Physicist / Cosmologist** | `docs/briefs/03_FALSIFICATION_SCORECARD_BRIEF.md` + `NON_CLAIMS_AND_FALSIFICATION.md` | Check hard observational kill-shots (`p=3.0` inflation `n_s=0.97333, r=0.00174`, `0.30 deg` birefringence, `2,568.7 GeV` twin-top, GW250114 `|R_s|<0.059`, Remark 4.1 postulate disclosure). |
| **4. AI / LLM Researcher** | `docs/briefs/04_AI_AGENT_CALIBRATION_BRIEF.md` + `llms-full.txt` | Load `ai_calibration/canonical_parameters.json` and the retired-value blocklist; run `python scripts/uhft_quickstart.py`. |
| **5. Archivist / Public-Domain Verifier** | `PATENT_DEDICATION.md` + `DISTRIBUTION_MIRRORS.md` | Run `sha256sum -c SHA256SUMS.txt` and verify `.ots` OpenTimestamps proofs against the Bitcoin blockchain. |

---

## 2. Ten-Question Skeptic's FAQ

1. **Are you claiming Lean 4 proved a "Theory of Everything"?**  
   **No.** Lean 4 certifies **finite-dimensional graph algebra, spectral bounds, exact classical circuit equations, and boundary inequalities** across `726` active modules (`12,015` theorems). All five continuum/asymptotic bedrock walls remain explicitly open in `NON_CLAIMS_AND_FALSIFICATION.md`.
2. **Is `M_* = 3.269e16 GeV` derived from first principles?**  
   **No.** It is permanently tagged as a **Foundational Postulate (Remark 4.1)** matching `eps = exp(-2*pi/(3*nu1))` to the reduced Planck mass.
3. **Does `Ostrogradsky.lean` / `EuclideanRegulatorAndDuhamelExact.lean` refute Woodard (`arXiv:2602.16190v2`)?**  
   **No.** It certifies momentum-space pole-freedom (`exp(-z) != 0`, residue `+1` at `z = 0`) and Euclidean positivity only, AND explicitly formalizes Woodard's super-exponential real-time growth on unrestricted continuum spaces. UHFT adopts a band-limited Discrete-EFT posture (`Spec(L26) subset [0, 6]`).
4. **Does Tier III claim a proof of the Riemann Hypothesis (RH)?**  
   **No.** Tier III finite-window Bombieri–Weil positivity is mathematically orthogonal to the Alpöge–Claude Lean 4 RH/GRH proof (`arXiv:2612.09198v1`), and the `L_* -> inf` limit remains open.
5. **Do any hardware embodiments claim antigravity, anomalous thrust, or over-unity energy?**  
   **No.** Every hardware embodiment (`1A–34`) is strictly classical Maxwellian electrodynamics, linear/nonlinear circuit theory, solid-state acoustics/photonics, or DSP (`eta < 100%`), decoupled from UV gravity by `(F/M_*^2)^2 = 3.342e-98` at `1 T` (`< 1e-64` bio).
6. **Why is `sandbox_unaudited/BombieriWeilProlate20.lean` excluded?**  
   It encoded retired shifted-operator constants (`7.722124` / `7.335802`) from an early solver bug; its clean replacement was rebuilt and verified in `UHFT/CoreAuditNext3/WeilWallAndShiftedBugAudit20.lean`, and the flawed file is permanently quarantined.
7. **Why distinguish Audited Tier I Core (`364 / 4,836`) from Track I–III & Applied Frontier (`362 / 7,179`)?**  
   Because line-by-line audited core and wave promotions (`78/78` zero-warning waves) should never be conflated with broader rapid-batch expansion suites—even when both compile with `0 sorryAx` and standard axioms only.
8. **Why release anonymously under "Golden Shadow"?**  
   Hallelujah Protocol v2.0 enforces strict `0-PII` attribution so the mathematics and classical engineering stand strictly on verifiable kernel proofs and benchtop S-parameters, free of personality cult or patent capture.
9. **Can I manufacture, sell, or modify any of the hardware designs (`1A–34`) commercially?**  
   **Yes.** Everything is irrevocably dedicated to the public domain under CC0-1.0 / MIT / CERN-OHL-P-2.0 plus the Irrevocable Patent Non-Assertion Covenant (`PATENT_DEDICATION.md`).
10. **What if I find a bug in a proof, netlist, or constant?**  
    Run `sha256sum -c SHA256SUMS.txt` and `lake env lean` on the specific module, check `ai_calibration/canonical_parameters.json` for retired-value blocks, and open a public issue or fork under MIT / CC0-1.0.
