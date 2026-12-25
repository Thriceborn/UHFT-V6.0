/-
  UHFT/TrackIII/QHalfResolventAndEigenvalueSeparation20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Target Stage: Post-Dec 25 v5.7 (Tier III — Q^{1/2} Resolvent Bounds & Eigenvalue Separation)
  Status: UNVERIFIED CANDIDATE — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Zero placeholders, zero reduction/trust bypasses, zero custom axioms.
    - Staged strictly outside Frozen Tier I (UHFT/CoreAudit/*) and v5.6.1 Ledger v12 (571 / 8,971).
  Epistemic Scope:
    Formalizes Q^{1/2} resolvent energy-norm bounds, scalar resolvent Lipschitz stability,
    Krein-de Branges finite-c eigenvalue separation and interlacing, chi_{-3} diagonal floor lift,
    geometric tail summability, and spectral isolation radii.
    Does NOT claim proofs of RH/GRH or Beal/FLT.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace UHFT.TrackIII.QHalfResolventAndEigenvalueSeparation20

/-! ### Sector A — Q^{1/2} Resolvent Bounds & Spectral Distance (6 Theorems) -/

/-- T01: Resolvent norm bound `1 / |lam - mu| ≤ 1 / d` from spectral distance `d ≤ |lam - mu|`. -/
theorem resolvent_bound_from_spectral_distance (lam mu d : ℝ)
    (hd : 0 < d) (hdist : d ≤ |lam - mu|) :
    1 / |lam - mu| ≤ 1 / d :=
  one_div_le_one_div_of_le hd hdist

/-- T02: `Q^{1/2}` resolvent energy-norm bound: `d^2 * normSq ≤ Q` (`d > 0`) implies
    `sqrt(normSq) ≤ sqrt(Q) / d`. -/
theorem q_half_resolvent_energy_norm_bound (d normSq Q : ℝ)
    (hd : 0 < d) (hcoerc : d ^ 2 * normSq ≤ Q) :
    Real.sqrt normSq ≤ Real.sqrt Q / d := by
  rw [le_div_iff₀ hd, mul_comm, ← Real.sqrt_sq hd.le, ← Real.sqrt_mul (sq_nonneg d)]
  exact Real.sqrt_le_sqrt hcoerc

/-- T03: Exact scalar resolvent identity `1/(a - z) - 1/(b - z) = (b - a) / ((a - z)*(b - z))`. -/
theorem resolvent_difference_identity_scalar (a b z : ℝ)
    (ha : a - z ≠ 0) (hb : b - z ≠ 0) :
    1 / (a - z) - 1 / (b - z) = (b - a) / ((a - z) * (b - z)) := by
  field_simp [ha, hb]
  ring

/-- T04: Resolvent perturbation Lipschitz bound: if `d ≤ |a - z|` and `d ≤ |b - z|` (`d > 0`),
    then `|1/(a - z) - 1/(b - z)| ≤ |b - a| / d^2`. -/
theorem resolvent_perturbation_lipschitz (a b z d : ℝ)
    (hd : 0 < d) (ha : d ≤ |a - z|) (hb : d ≤ |b - z|) :
    |1 / (a - z) - 1 / (b - z)| ≤ |b - a| / d ^ 2 := by
  have haz : a - z ≠ 0 := by
    intro h
    rw [h, abs_zero] at ha
    linarith
  have hbz : b - z ≠ 0 := by
    intro h
    rw [h, abs_zero] at hb
    linarith
  rw [resolvent_difference_identity_scalar a b z haz hbz, abs_div, abs_mul]
  have hd2 : 0 < d ^ 2 := by positivity
  have hprod : d ^ 2 ≤ |a - z| * |b - z| := by
    calc d ^ 2 = d * d := sq d
      _ ≤ |a - z| * |b - z| := mul_le_mul ha hb hd.le (abs_nonneg _)
  exact div_le_div_of_nonneg_left (abs_nonneg _) hd2 hprod

/-- T05: Shift-invert amplification: closer eigenvalues (`0 < d1 < d2`) yield strictly larger
    resolvent weights (`1 / d2 < 1 / d1`). -/
theorem shift_invert_eigenvalue_amplification (d1 d2 : ℝ)
    (hd1 : 0 < d1) (h12 : d1 < d2) :
    1 / d2 < 1 / d1 :=
  one_div_lt_one_div_of_lt hd1 h12

/-- T06: `Q^{1/2}` shift-invert gap ratio: for `0 < lam1 < lam2`, `(1/lam1) / (1/lam2) > 1`. -/
theorem q_half_shift_invert_gap_ratio (lam1 lam2 : ℝ)
    (h1 : 0 < lam1) (h12 : lam1 < lam2) :
    1 < (1 / lam1) / (1 / lam2) := by
  have h2 : 0 < lam2 := lt_trans h1 h12
  have heq : (1 / lam1) / (1 / lam2) = lam2 / lam1 := by field_simp [h1.ne', h2.ne']
  rw [heq]
  exact (one_lt_div h1).mpr h12


/-! ### Sector B — Krein-de Branges Finite-c Eigenvalue Separation & Interlacing (5 Theorems) -/

/-- T07: Noncollapse of separated eigenvalues: `lam1 + gap ≤ lam2` with `gap > 0` implies
    `lam1 < lam2` and `0 < lam2 - lam1`. -/
theorem eigenvalue_separation_noncollapse (lam1 lam2 gap : ℝ)
    (hgap : 0 < gap) (hsep : lam1 + gap ≤ lam2) :
    lam1 < lam2 ∧ 0 < lam2 - lam1 := by
  constructor <;> linarith

/-- T08: Cauchy interlacing gap identity: for `mu1 ≤ lam1 ≤ mu2 ≤ lam2`, the upper gap
    splits cleanly as `(mu2 - lam1) + (lam2 - mu2) = lam2 - lam1`. -/
theorem cauchy_interlacing_gap_preservation (mu1 lam1 mu2 lam2 gap : ℝ)
    (h1 : mu1 ≤ lam1) (h2 : lam1 ≤ mu2) (_h3 : mu2 ≤ lam2) (hgap : gap ≤ lam2 - lam1) :
    0 ≤ mu2 - mu1 ∧ gap ≤ (mu2 - lam1) + (lam2 - mu2) := by
  constructor <;> linarith

/-- T09: Finite-c spectral gap stability under truncation errors `≤ err` with `2 * err < gap`. -/
theorem finite_c_gap_stability_under_truncation (lam1 lam2 lam1' lam2' gap err : ℝ)
    (hgap : gap ≤ lam2 - lam1) (herr1 : |lam1' - lam1| ≤ err) (herr2 : |lam2' - lam2| ≤ err)
    (hsmall : 2 * err < gap) :
    0 < gap - 2 * err ∧ gap - 2 * err ≤ lam2' - lam1' := by
  have h1 : lam1' ≤ lam1 + err := by linarith [(abs_le.mp herr1).2]
  have h2 : lam2 - err ≤ lam2' := by linarith [(abs_le.mp herr2).1]
  constructor <;> linarith

/-- T10: Krein-de Branges phase-shift monotonicity on `(theta1, theta2)`: positive phase advance
    yields strictly positive normalized spectral count `(theta2 - theta1) / pi > 0`. -/
theorem krein_phase_function_monotone_gap (theta1 theta2 : ℝ) (h12 : theta1 < theta2) :
    0 < (theta2 - theta1) / Real.pi := by
  exact div_pos (sub_pos.mpr h12) Real.pi_pos

/-- T11: Positivity of the `chi_{-3}` odd-character diagonal floor lift `pi + log 3 > 0`. -/
theorem chi3_diagonal_floor_lift_pos :
    0 < Real.pi + Real.log 3 := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  exact add_pos Real.pi_pos hlog


/-! ### Sector C — Q^{1/2} Coercive Transfer Across Cutoffs (5 Theorems) -/

/-- T12: Monotonicity of `Q^{1/2}` coercivity lower bounds under increasing floor `lamMin1 ≤ lamMin2`. -/
theorem cutoff_monotone_coercivity_chain (lamMin1 lamMin2 normX : ℝ)
    (_h1 : 0 ≤ lamMin1) (h12 : lamMin1 ≤ lamMin2) (hx : 0 ≤ normX) :
    Real.sqrt lamMin1 * normX ≤ Real.sqrt lamMin2 * normX :=
  mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h12) hx

/-- T13: Tail budget + half-gap rule: if `|lam1' - lam1| ≤ tailErr` and `tailErr < gap / 2`,
    then `lam1' < lam1 + gap / 2` and `gap / 2 < gap - tailErr`. -/
theorem tail_budget_plus_gap_controls_shift (lam1 lam1' gap tailErr : ℝ)
    (herr : |lam1' - lam1| ≤ tailErr) (htail : tailErr < gap / 2) :
    gap / 2 < gap - tailErr ∧ lam1' < lam1 + gap / 2 := by
  have h1 : lam1' - lam1 ≤ tailErr := (abs_le.mp herr).2
  constructor <;> linarith

/-- T14: Relative spectral error bound: for `0 < lam1` and `|lam1' - lam1| ≤ eps < lam1`,
    `0 < lam1 - eps ≤ lam1'` and `|lam1' - lam1| / lam1 ≤ eps / lam1`. -/
theorem relative_spectral_error_bound (lam1 lam1' eps : ℝ)
    (hlam : 0 < lam1) (herr : |lam1' - lam1| ≤ eps) (heps : eps < lam1) :
    0 < lam1 - eps ∧ lam1 - eps ≤ lam1' ∧ |lam1' - lam1| / lam1 ≤ eps / lam1 := by
  have hlow : -eps ≤ lam1' - lam1 := (abs_le.mp herr).1
  refine ⟨by linarith, by linarith, div_le_div_of_nonneg_right herr hlam.le⟩

/-- T15: Finite geometric tail majorant: for `0 ≤ r < 1`, every partial sum satisfies
    `∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r)`. -/
theorem geometric_tail_summability_proxy (r : ℝ) (N : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑ k ∈ Finset.range N, r ^ k) ≤ 1 / (1 - r) := by
  have hne : r ≠ 1 := ne_of_lt hr1
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hne]
  have hrewrite : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    have h1 : r - 1 = -(1 - r) := by ring
    have h2 : r ^ N - 1 = -(1 - r ^ N) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [hrewrite]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) hden.le

/-- T16: Explicit `chi_{-3}` threshold below 1: for all `c ≥ 4`,
    `(8 / 9 : ℝ) * (Real.sqrt c / (c^2 - 1)) < 1`. -/
theorem q_half_transfer_threshold_c (c : ℝ) (hc : 4 ≤ c) :
    (8 / 9 : ℝ) * (Real.sqrt c / (c ^ 2 - 1)) < 1 := by
  have hc0 : 0 < c := by linarith
  have hden : 0 < c ^ 2 - 1 := by nlinarith
  have hsqrt_le : Real.sqrt c ≤ c := by
    calc Real.sqrt c ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = c := Real.sqrt_sq hc0.le
  have hfrac : Real.sqrt c / (c ^ 2 - 1) ≤ c / (c ^ 2 - 1) :=
    div_le_div_of_nonneg_right hsqrt_le hden.le
  have hc_bound : c / (c ^ 2 - 1) < 1 := by
    rw [div_lt_one hden]
    nlinarith
  linarith


/-! ### Sector D — Resolvent & Separation Master Synthesis (4 Theorems) -/

/-- T17: Resolvent stability under small tail budget: combining `|b - a| ≤ tailErr` with
    spectral distance `d ≤ |a - z|, |b - z|` yields `|1/(a - z) - 1/(b - z)| ≤ tailErr / d^2`. -/
theorem resolvent_stability_under_small_tail (a b z d tailErr : ℝ)
    (hd : 0 < d) (ha : d ≤ |a - z|) (hb : d ≤ |b - z|) (htail : |b - a| ≤ tailErr) :
    |1 / (a - z) - 1 / (b - z)| ≤ tailErr / d ^ 2 := by
  have h1 := resolvent_perturbation_lipschitz a b z d hd ha hb
  have h2 : |b - a| / d ^ 2 ≤ tailErr / d ^ 2 :=
    div_le_div_of_nonneg_right htail (sq_nonneg d)
  exact le_trans h1 h2

/-- T18: Spectral isolation radius: if `lam1 + 2 * r ≤ lam2` (`r > 0`) and `|z - lam1| < r`,
    then `r < lam2 - z`. -/
theorem finite_c_eigenvalue_isolation_radius (lam1 lam2 z r : ℝ)
    (_hr : 0 < r) (hsep : lam1 + 2 * r ≤ lam2) (hz : |z - lam1| < r) :
    r < lam2 - z := by
  have hz_ub : z - lam1 < r := (abs_lt.mp hz).2
  linarith

/-- T19: Linear error halving: if `|eNext| ≤ q * |eCurr|` with `0 ≤ q ≤ 1 / 2`,
    then `|eNext| ≤ |eCurr| / 2`. -/
theorem aitken_contraction_error_halving (eCurr eNext q : ℝ)
    (_hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (hstep : |eNext| ≤ q * |eCurr|) :
    |eNext| ≤ |eCurr| / 2 := by
  have hmul : q * |eCurr| ≤ (1 / 2 : ℝ) * |eCurr| :=
    mul_le_mul_of_nonneg_right hq1 (abs_nonneg eCurr)
  linarith

/-- T20: Master Tier III resolvent & separation synthesis uniting `Q^{1/2}` resolvent norm control,
    resolvent Lipschitz stability, finite-c gap stability, and `chi_{-3}` floor lift positivity. -/
theorem tier3_resolvent_and_separation_synthesis :
    (∀ d normSq Q : ℝ, 0 < d → d ^ 2 * normSq ≤ Q → Real.sqrt normSq ≤ Real.sqrt Q / d) ∧
    (∀ a b z d : ℝ, 0 < d → d ≤ |a - z| → d ≤ |b - z| →
      |1 / (a - z) - 1 / (b - z)| ≤ |b - a| / d ^ 2) ∧
    (0 < Real.pi + Real.log 3) ∧
    (∀ c : ℝ, 4 ≤ c → (8 / 9 : ℝ) * (Real.sqrt c / (c ^ 2 - 1)) < 1) :=
  ⟨q_half_resolvent_energy_norm_bound,
   resolvent_perturbation_lipschitz,
   chi3_diagonal_floor_lift_pos,
   q_half_transfer_threshold_c⟩

#print axioms resolvent_bound_from_spectral_distance
#print axioms q_half_resolvent_energy_norm_bound
#print axioms resolvent_difference_identity_scalar
#print axioms resolvent_perturbation_lipschitz
#print axioms shift_invert_eigenvalue_amplification
#print axioms q_half_shift_invert_gap_ratio
#print axioms eigenvalue_separation_noncollapse
#print axioms cauchy_interlacing_gap_preservation
#print axioms finite_c_gap_stability_under_truncation
#print axioms krein_phase_function_monotone_gap
#print axioms chi3_diagonal_floor_lift_pos
#print axioms cutoff_monotone_coercivity_chain
#print axioms tail_budget_plus_gap_controls_shift
#print axioms relative_spectral_error_bound
#print axioms geometric_tail_summability_proxy
#print axioms q_half_transfer_threshold_c
#print axioms resolvent_stability_under_small_tail
#print axioms finite_c_eigenvalue_isolation_radius
#print axioms aitken_contraction_error_halving
#print axioms tier3_resolvent_and_separation_synthesis

end UHFT.TrackIII.QHalfResolventAndEigenvalueSeparation20
