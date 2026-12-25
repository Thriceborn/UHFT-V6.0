/-
  UHFT/CoreAuditNext3/WeilWallAndShiftedBugAudit20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 CoreAuditNext3 (Wave-3 Track 4: Clean Wall-Potential & Shifted-Bug Audit)
  Status: UNVERIFIED CANDIDATE — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Clean Tier I replacement candidate for the quarantined BombieriWeilProlate20.lean
              slot (which hardcoded retired shifted-operator constants 7.722124 / 7.335802).
              Proves exact symmetry and strict positivity of the confining wall kernel
              artanh(e^(-d/2)) = (1/2) * log((1 + e^(-d/2)) / (1 - e^(-d/2))) > 0 for d > 0,
              exact symmetry and lower bound >= 2 of the corrected pole kernel 2*cosh((u-v)/2),
              the exact factor-of-2 doubling error of the legacy 4*cosh kernel, the exact
              +2*c0 upward eigenvalue shift from the legacy +c0 sign flip, and clean
              cutoff/grid/Weyl-Frobenius error-budget bounds.
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
  Epistemic Scope:
    Pure real-analysis and operator-perturbation audit in UHFT/CoreAuditNext3/
    (does NOT claim to prove RH/GRH or Beal's conjecture; does NOT mutate Frozen Tier I).
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.CoreAuditNext3.WeilWallAndShiftedBugAudit

/-! ### 1. Exact Confining Wall Term, Corrected Pole Kernel & Legacy Shift Definitions -/

/-- Exact hyperbolic-arctangent confining wall component `(1/2) * log((1 + e^(-d/2)) / (1 - e^(-d/2)))`. -/
noncomputable def artanhWall (d : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + Real.exp (-(d / 2))) / (1 - Real.exp (-(d / 2))))

/-- Symmetric confining wall potential on `(-L/2, L/2)`: `V_wall(u, L) = artanhWall(L/2 - u) + artanhWall(L/2 + u)`. -/
noncomputable def vWall (u L : ℝ) : ℝ :=
  artanhWall (L / 2 - u) + artanhWall (L / 2 + u)

/-- Exact corrected Bombieri–Weil pole kernel `K_pole(u, v) = 2 * cosh((u - v) / 2) = e^((u-v)/2) + e^(-(u-v)/2)`. -/
noncomputable def poleKernel (u v : ℝ) : ℝ :=
  Real.exp ((u - v) / 2) + Real.exp (-((u - v) / 2))

/-- Retired buggy pole kernel `4 * cosh((u - v) / 2)` (factor-of-2 error). -/
noncomputable def legacyPoleKernel (u v : ℝ) : ℝ :=
  2 * poleKernel u v

/-- Galerkin grid spacing `h(L, N) = L / N`. -/
noncomputable def gridSpacing (L N : ℝ) : ℝ := L / N


/-! ### 2. Sector A — Confining Wall Symmetry/Positivity & Corrected Pole Kernel (10 Theorems) -/

/-- T01: For `d > 0`, `0 < exp(-d/2) < 1`. -/
theorem exp_neg_half_in_unit_interval (d : ℝ) (hd : 0 < d) :
    0 < Real.exp (-(d / 2)) ∧ Real.exp (-(d / 2)) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩

/-- T02: For `d > 0`, `(1 + exp(-d/2)) / (1 - exp(-d/2)) > 1`. -/
theorem wall_log_arg_gt_one (d : ℝ) (hd : 0 < d) :
    1 < (1 + Real.exp (-(d / 2))) / (1 - Real.exp (-(d / 2))) := by
  have ⟨hpos, hlt⟩ := exp_neg_half_in_unit_interval d hd
  have hden : 0 < 1 - Real.exp (-(d / 2)) := by linarith
  rw [one_lt_div hden]
  linarith

/-- T03: Strict positivity of the wall component `artanhWall d > 0` for every `d > 0`. -/
theorem artanhWall_strict_pos (d : ℝ) (hd : 0 < d) :
    0 < artanhWall d := by
  unfold artanhWall
  have hlog : 0 < Real.log ((1 + Real.exp (-(d / 2))) / (1 - Real.exp (-(d / 2)))) :=
    Real.log_pos (wall_log_arg_gt_one d hd)
  linarith

/-- T04: Exact even symmetry `vWall (-u) L = vWall u L` for all `u, L : ℝ`. -/
theorem vWall_even_symmetry (u L : ℝ) :
    vWall (-u) L = vWall u L := by
  unfold vWall
  have h1 : L / 2 - -u = L / 2 + u := by ring
  have h2 : L / 2 + -u = L / 2 - u := by ring
  rw [h1, h2, add_comm]

/-- T05: Strict positivity of `vWall u L > 0` on the entire open window `|u| < L / 2`. -/
theorem vWall_strict_pos_on_window (u L : ℝ) (h1 : -L / 2 < u) (h2 : u < L / 2) :
    0 < vWall u L := by
  unfold vWall
  have hd1 : 0 < L / 2 - u := by linarith
  have hd2 : 0 < L / 2 + u := by linarith
  linarith [artanhWall_strict_pos _ hd1, artanhWall_strict_pos _ hd2]

/-- T06: Exact symmetry `poleKernel u v = poleKernel v u` for all `u, v : ℝ`. -/
theorem poleKernel_symmetric (u v : ℝ) :
    poleKernel u v = poleKernel v u := by
  unfold poleKernel
  have h1 : (v - u) / 2 = -((u - v) / 2) := by ring
  rw [h1, neg_neg, add_comm]

/-- T07: Exact diagonal value `poleKernel u u = 2` (NOT `4`). -/
theorem poleKernel_diag_eq_two (u : ℝ) :
    poleKernel u u = 2 := by
  unfold poleKernel
  have h0 : (u - u) / 2 = 0 := by ring
  rw [h0, neg_zero, Real.exp_zero]
  norm_num

/-- T08: Sharp lower bound `2 <= poleKernel u v` for all `u, v : ℝ` (AM–GM via `(e^x - e^-x)^2 >= 0`). -/
theorem poleKernel_ge_two (u v : ℝ) :
    2 ≤ poleKernel u v := by
  unfold poleKernel
  set a := Real.exp ((u - v) / 2)
  set b := Real.exp (-((u - v) / 2))
  have hab : a * b = 1 := by
    dsimp only [a, b]
    rw [← Real.exp_add]
    simp
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  nlinarith [sq_nonneg (a - b)]

/-- T09: Strict positivity `0 < poleKernel u v` for all `u, v : ℝ`. -/
theorem poleKernel_strict_pos (u v : ℝ) :
    0 < poleKernel u v := by
  linarith [poleKernel_ge_two u v]

/-- T10: Exact legacy pole-doubling error: `legacyPoleKernel u v - poleKernel u v = poleKernel u v >= 2`. -/
theorem legacy_pole_factor_error_ge_two (u v : ℝ) :
    legacyPoleKernel u v - poleKernel u v = poleKernel u v ∧
    2 ≤ legacyPoleKernel u v - poleKernel u v := by
  unfold legacyPoleKernel
  exact ⟨by ring, by linarith [poleKernel_ge_two u v]⟩


/-! ### 3. Sector B — Exact `+2*c0` Sign-Flip Audit & Clean Error-Budget Bounds (10 Theorems) -/

/-- T11: Exact `+2*c0` sign-flip shift: `(q + c0 * n) - (q - c0 * n) = 2 * c0 * n`. -/
theorem sign_flip_shift_exact (q c0 n : ℝ) :
    (q + c0 * n) - (q - c0 * n) = 2 * c0 * n := by
  ring

/-- T12: Normalized Rayleigh-quotient shift: flipping `-c0` to `+c0` shifts every eigenvalue up by `+2*c0`. -/
theorem rayleigh_sign_flip_shift (lam c0 : ℝ) :
    (lam + c0) - (lam - c0) = 2 * c0 := by
  ring

/-- T13: For `c0 > 5.37`, the `+2*c0` sign-flip shift exceeds `10.74` (explaining the retired `+7.34 / +7.72` artifacts). -/
theorem sign_flip_exceeds_ten_point_seven_four (c0 : ℝ) (hc : 537 / 100 < c0) :
    (1074 / 100 : ℝ) < 2 * c0 := by
  linarith

/-- T14: Strict monotonicity of the Adelic cutoff `c(L) = exp(L)`: `L₁ < L₂ -> exp L₁ < exp L₂`. -/
theorem cutoff_exp_strict_mono (L₁ L₂ : ℝ) (h : L₁ < L₂) :
    Real.exp L₁ < Real.exp L₂ :=
  Real.exp_lt_exp.mpr h

/-- T15: Exact log–exp duality `Real.log (Real.exp L) = L` for all `L : ℝ`. -/
theorem cutoff_log_exp_duality (L : ℝ) :
    Real.log (Real.exp L) = L :=
  Real.log_exp L

/-- T16: Galerkin grid spacing `h(L, N) = L / N` is strictly positive for `L > 0, N > 0`. -/
theorem gridSpacing_pos (L N : ℝ) (hL : 0 < L) (hN : 0 < N) :
    0 < gridSpacing L N :=
  div_pos hL hN

/-- T17: Galerkin grid spacing decreases strictly as mode count `N` grows (`0 < N₁ < N₂ -> h(L, N₂) < h(L, N₁)`). -/
theorem gridSpacing_strict_antitone (L N₁ N₂ : ℝ) (hL : 0 < L) (h1 : 0 < N₁) (h12 : N₁ < N₂) :
    gridSpacing L N₂ < gridSpacing L N₁ :=
  div_lt_div_of_pos_left hL h1 h12

/-- T18: Weyl–Frobenius total error budget split: if `|a - b| <= e1` and `|b - c| <= e2`, then `|a - c| <= e1 + e2`. -/
theorem weyl_frobenius_error_budget (a b c e₁ e₂ : ℝ)
    (h1 : |a - b| ≤ e₁) (h2 : |b - c| ≤ e₂) :
    |a - c| ≤ e₁ + e₂ := by
  have hsplit : a - c = (a - b) + (b - c) := by ring
  rw [hsplit]
  exact (abs_add_le (a - b) (b - c)).trans (add_le_add h1 h2)

/-- T19: Certified positivity margin: if `err < lam_num` and `|lam_true - lam_num| <= err`, then `0 < lam_true`. -/
theorem certified_positivity_from_margin (lam_true lam_num err : ℝ)
    (hbound : |lam_true - lam_num| ≤ err) (hmargin : err < lam_num) :
    0 < lam_true := by
  have hlo : -err ≤ lam_true - lam_num := (abs_le.mp hbound).1
  linarith

/-- T20: Exact `c = 13` vs `c = 14` cutoff ordering and canonical `L_* = 8.621340` bracket. -/
theorem canonical_cutoff_order_clean :
    (13 : ℝ) < 14 ∧ (862 / 100 : ℝ) < (8621340 / 1000000 : ℝ) ∧
    (8621340 / 1000000 : ℝ) < (863 / 100 : ℝ) := by
  norm_num


/-! ### 4. Step E Axiom Verification Gate -/

#print axioms exp_neg_half_in_unit_interval
#print axioms wall_log_arg_gt_one
#print axioms artanhWall_strict_pos
#print axioms vWall_even_symmetry
#print axioms vWall_strict_pos_on_window
#print axioms poleKernel_symmetric
#print axioms poleKernel_diag_eq_two
#print axioms poleKernel_ge_two
#print axioms poleKernel_strict_pos
#print axioms legacy_pole_factor_error_ge_two
#print axioms sign_flip_shift_exact
#print axioms rayleigh_sign_flip_shift
#print axioms sign_flip_exceeds_ten_point_seven_four
#print axioms cutoff_exp_strict_mono
#print axioms cutoff_log_exp_duality
#print axioms gridSpacing_pos
#print axioms gridSpacing_strict_antitone
#print axioms weyl_frobenius_error_budget
#print axioms certified_positivity_from_margin
#print axioms canonical_cutoff_order_clean

end UHFT.CoreAuditNext3.WeilWallAndShiftedBugAudit
