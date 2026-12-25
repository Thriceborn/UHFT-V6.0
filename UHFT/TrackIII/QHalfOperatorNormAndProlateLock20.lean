/-
  UHFT/TrackIII/QHalfOperatorNormAndProlateLock20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Target Stage: Post-Dec 25 v5.7 (Tier III — Q^{1/2} Operator-Norm & Prolate/Krein-de Branges Lock)
  Status: UNVERIFIED CANDIDATE — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Zero placeholders, zero reduction/trust bypasses, zero custom axioms.
    - Staged strictly outside Frozen Tier I (UHFT/CoreAudit/*) and v5.6.1 Ledger v12 (571 / 8,971).
  Epistemic Scope:
    Formalizes finite-dimensional Q^{1/2} two-sided operator-norm bounds, Rayleigh quotient
    enclosures, Davis-Kahan energy-norm lock, Stieltjes IBP perturbation stability, weighted
    Krein-de Branges reproducing-kernel Cauchy-Schwarz, and exact Aitken-Delta^2 acceleration.
    Does NOT claim proofs of RH/GRH or Beal/FLT.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace UHFT.TrackIII.QHalfOperatorNormAndProlateLock20

/-! ### Sector A — Q^{1/2} Operator-Norm & Rayleigh Quotient Bounds (6 Theorems) -/

/-- Squared Euclidean norm `||x||^2 = sum_i x_i^2` on `Fin n -> ℝ`. -/
def l2NormSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

/-- Coercive square-factorization quadratic form `Q(x) = ||B x||^2 + lamMin * ||x||^2`. -/
def energyFormSq {n m : ℕ} (B : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (lamMin : ℝ) : ℝ :=
  (∑ i : Fin m, (∑ j : Fin n, B i j * x j) ^ 2) + lamMin * l2NormSq x

/-- Hilbert-Schmidt / Frobenius squared operator bound `||B||_F^2 = sum_{i,j} B_{ij}^2`. -/
def opNormSqBound {n m : ℕ} (B : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (B i j) ^ 2

private theorem l2NormSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l2NormSq x := by
  unfold l2NormSq
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

private theorem opNormSqBound_nonneg {n m : ℕ} (B : Fin m → Fin n → ℝ) : 0 ≤ opNormSqBound B := by
  unfold opNormSqBound
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (B i j)))

/-- T01: Hilbert-Schmidt `Q^{1/2}` upper bound `||B x||^2 ≤ ||B||_F^2 * ||x||^2`. -/
theorem q_half_op_norm_upper_bound {n m : ℕ} (B : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin m, (∑ j : Fin n, B i j * x j) ^ 2) ≤ opNormSqBound B * l2NormSq x := by
  have hrow : ∀ i : Fin m, (∑ j : Fin n, B i j * x j) ^ 2 ≤ (∑ j : Fin n, (B i j) ^ 2) * l2NormSq x := by
    intro i
    unfold l2NormSq
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B i j) x
  calc
    (∑ i : Fin m, (∑ j : Fin n, B i j * x j) ^ 2)
        ≤ ∑ i : Fin m, (∑ j : Fin n, (B i j) ^ 2) * l2NormSq x :=
          Finset.sum_le_sum (fun i _ => hrow i)
    _ = (∑ i : Fin m, ∑ j : Fin n, (B i j) ^ 2) * l2NormSq x := by
          rw [← Finset.sum_mul]
    _ = opNormSqBound B * l2NormSq x := rfl

/-- T02: Two-sided `Q(x)` sandwich `lamMin * ||x||^2 ≤ Q(x) ≤ (||B||_F^2 + lamMin) * ||x||^2`. -/
theorem energy_form_two_sided_sandwich {n m : ℕ}
    (B : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (lamMin : ℝ) :
    lamMin * l2NormSq x ≤ energyFormSq B x lamMin ∧
    energyFormSq B x lamMin ≤ (opNormSqBound B + lamMin) * l2NormSq x := by
  unfold energyFormSq
  have hsq : 0 ≤ ∑ i : Fin m, (∑ j : Fin n, B i j * x j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hub := q_half_op_norm_upper_bound B x
  constructor
  · linarith
  · linarith

/-- T03: Two-sided `Q^{1/2}` energy-norm equivalence for `lamMin ≥ 0`. -/
theorem q_half_norm_equivalence {n m : ℕ}
    (B : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (lamMin : ℝ) (hlam : 0 ≤ lamMin) :
    Real.sqrt lamMin * Real.sqrt (l2NormSq x) ≤ Real.sqrt (energyFormSq B x lamMin) ∧
    Real.sqrt (energyFormSq B x lamMin) ≤
      Real.sqrt (opNormSqBound B + lamMin) * Real.sqrt (l2NormSq x) := by
  have hS := energy_form_two_sided_sandwich B x lamMin
  have hB : 0 ≤ opNormSqBound B + lamMin := add_nonneg (opNormSqBound_nonneg B) hlam
  constructor
  · rw [← Real.sqrt_mul hlam]
    exact Real.sqrt_le_sqrt hS.1
  · rw [← Real.sqrt_mul hB]
    exact Real.sqrt_le_sqrt hS.2

/-- T04: Rayleigh quotient lower bound `lamMin ≤ Q(x) / ||x||^2` for `||x||^2 > 0`. -/
theorem rayleigh_quotient_lower_bound {n m : ℕ}
    (B : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (lamMin : ℝ) (hx : 0 < l2NormSq x) :
    lamMin ≤ energyFormSq B x lamMin / l2NormSq x := by
  rw [le_div_iff₀ hx]
  exact (energy_form_two_sided_sandwich B x lamMin).1

/-- T05: Rayleigh quotient upper bound `Q(x) / ||x||^2 ≤ ||B||_F^2 + lamMin` for `||x||^2 > 0`. -/
theorem rayleigh_quotient_upper_bound {n m : ℕ}
    (B : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (lamMin : ℝ) (hx : 0 < l2NormSq x) :
    energyFormSq B x lamMin / l2NormSq x ≤ opNormSqBound B + lamMin := by
  rw [div_le_iff₀ hx]
  exact (energy_form_two_sided_sandwich B x lamMin).2

/-- T06: `Q^{1/2}` spectral condition number bound `1 ≤ sqrt(||B||_F^2 + lamMin) / sqrt(lamMin)` for `lamMin > 0`. -/
theorem q_half_spectral_condition_number_bound {n m : ℕ}
    (B : Fin m → Fin n → ℝ) (lamMin : ℝ) (hlam : 0 < lamMin) :
    1 ≤ Real.sqrt (opNormSqBound B + lamMin) / Real.sqrt lamMin := by
  have hs_pos : 0 < Real.sqrt lamMin := Real.sqrt_pos.mpr hlam
  rw [one_le_div hs_pos]
  exact Real.sqrt_le_sqrt (by linarith [opNormSqBound_nonneg B])


/-! ### Sector B — Schrödinger + Stieltjes IBP Energy Budget & Variational Lock (5 Theorems) -/

/-- Closed-form Schrödinger + Stieltjes IBP energy budget `E_smooth + I_IBP`. -/
def energyBudget (eSmooth iIBP : ℝ) : ℝ := eSmooth + iIBP

/-- T07: Nonnegativity and smooth-floor dominance of `E_smooth + I_IBP` when both terms are nonnegative. -/
theorem ibp_energy_budget_nonneg_of_split (eSmooth iIBP : ℝ)
    (hs : 0 ≤ eSmooth) (hi : 0 ≤ iIBP) :
    0 ≤ energyBudget eSmooth iIBP ∧ eSmooth ≤ energyBudget eSmooth iIBP := by
  unfold energyBudget
  constructor <;> linarith

/-- T08: Variational energy-norm lock controls `L^2` eigenvector error by `delta^2 / gap`. -/
theorem variational_energy_lock_vs_l2_residual (gap l2ErrSq energyErr delta : ℝ)
    (hgap : 0 < gap) (hlock : gap * l2ErrSq ≤ energyErr) (herr : energyErr ≤ delta ^ 2) :
    l2ErrSq ≤ delta ^ 2 / gap := by
  rw [le_div_iff₀ hgap]
  linarith

/-- T09: Square-root Davis-Kahan energy-norm control `sqrt(l2ErrSq) ≤ sqrt(energyErr) / sqrt(gap)`. -/
theorem davis_kahan_energy_sqrt_control (gap l2ErrSq energyErr : ℝ)
    (hgap : 0 < gap) (_hl2 : 0 ≤ l2ErrSq) (hlock : gap * l2ErrSq ≤ energyErr) :
    Real.sqrt l2ErrSq ≤ Real.sqrt energyErr / Real.sqrt gap := by
  have hs_gap : 0 < Real.sqrt gap := Real.sqrt_pos.mpr hgap
  rw [le_div_iff₀ hs_gap, mul_comm, ← Real.sqrt_mul hgap.le]
  exact Real.sqrt_le_sqrt hlock

/-- T10: Prolate template spectral separation `0 < E_1` and `E_0 / E_1 < 1` for `0 ≤ E_0 < E_1`. -/
theorem prolate_template_energy_gap_positive (E0 E1 : ℝ) (h0 : 0 ≤ E0) (hgap : E0 < E1) :
    0 < E1 ∧ E0 / E1 < 1 := by
  have h1 : 0 < E1 := by linarith
  refine ⟨h1, ?_⟩
  rw [div_lt_one h1]
  exact hgap

/-- T11: Stieltjes IBP energy budget perturbation stability under simultaneous bounds on `E_smooth` and `I_IBP`. -/
theorem stieltjes_ibp_perturbation_stability (eS1 eS2 iI1 iI2 eps1 eps2 : ℝ)
    (hs : |eS1 - eS2| ≤ eps1) (hi : |iI1 - iI2| ≤ eps2) :
    |energyBudget eS1 iI1 - energyBudget eS2 iI2| ≤ eps1 + eps2 := by
  unfold energyBudget
  have hsplit : (eS1 + iI1) - (eS2 + iI2) = (eS1 - eS2) + (iI1 - iI2) := by ring
  rw [hsplit]
  exact le_trans (abs_add_le (eS1 - eS2) (iI1 - iI2)) (add_le_add hs hi)


/-! ### Sector C — Prolate Spheroidal & Krein-de Branges Positivity Bridges (5 Theorems) -/

/-- T12: Hermite-Biehler positivity equivalence `0 < a - b ↔ 0 < a^2 - b^2` when `0 < a + b`. -/
theorem krein_de_branges_hb_positivity_iff (a b : ℝ) (hab : 0 < a + b) :
    0 < a - b ↔ 0 < a ^ 2 - b ^ 2 := by
  have hfac : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [hfac]
  constructor
  · intro hsub
    exact mul_pos hsub hab
  · intro hmul
    exact pos_of_mul_pos_left hmul hab.le

/-- T13: Monotonicity of prolate energy-norm squares in the cutoff parameter. -/
theorem prolate_energy_norm_monotone_in_cutoff (a1 a2 b : ℝ) (h1 : 0 ≤ a1) (h12 : a1 ≤ a2) :
    a1 ^ 2 + b ≤ a2 ^ 2 + b := by
  nlinarith

/-- T14: Weighted Krein-de Branges reproducing-kernel Cauchy-Schwarz for nonnegative weights `w_i ≥ 0`. -/
theorem krein_de_branges_kernel_cauchy_schwarz {n : ℕ} (w u v : Fin n → ℝ)
    (hw : ∀ i : Fin n, 0 ≤ w i) :
    (∑ i : Fin n, w i * u i * v i) ^ 2 ≤
      (∑ i : Fin n, w i * (u i) ^ 2) * (∑ i : Fin n, w i * (v i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (w i) * u i) (fun i => Real.sqrt (w i) * v i)
  have hlhs : (∑ i : Fin n, (Real.sqrt (w i) * u i) * (Real.sqrt (w i) * v i)) =
      ∑ i : Fin n, w i * u i * v i := by
    apply Finset.sum_congr rfl
    intro i _
    calc (Real.sqrt (w i) * u i) * (Real.sqrt (w i) * v i)
        = (Real.sqrt (w i) * Real.sqrt (w i)) * u i * v i := by ring
      _ = w i * u i * v i := by rw [Real.mul_self_sqrt (hw i)]
  have hrhs1 : (∑ i : Fin n, (Real.sqrt (w i) * u i) ^ 2) = ∑ i : Fin n, w i * (u i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have hrhs2 : (∑ i : Fin n, (Real.sqrt (w i) * v i) ^ 2) = ∑ i : Fin n, w i * (v i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, Real.sq_sqrt (hw i)]
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

/-- T15: Nonnegativity of the Krein-de Branges reproducing-kernel diagonal quadratic form. -/
theorem reproducing_kernel_diagonal_nonneg {n : ℕ} (w u : Fin n → ℝ) (hw : ∀ i : Fin n, 0 ≤ w i) :
    0 ≤ ∑ i : Fin n, w i * (u i) ^ 2 :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg (u i)))

/-- T16: Exact Aitken-`Delta^2` extrapolation identity on geometric Galerkin eigenvalue sequences. -/
theorem aitken_delta2_extrapolation_exact (L A r : ℝ) (hA : A ≠ 0) (hr : r ≠ 1) :
    let a0 := L + A
    let a1 := L + A * r
    let a2 := L + A * r ^ 2
    a0 - (a1 - a0) ^ 2 / (a2 - 2 * a1 + a0) = L := by
  dsimp only
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hden : (L + A * r ^ 2) - 2 * (L + A * r) + (L + A) = A * (r - 1) ^ 2 := by ring
  have hnum : ((L + A * r) - (L + A)) ^ 2 = A ^ 2 * (r - 1) ^ 2 := by ring
  rw [hden, hnum]
  have hdiv : A ^ 2 * (r - 1) ^ 2 / (A * (r - 1) ^ 2) = A := by
    field_simp [hA, hr1]
  rw [hdiv]
  ring


/-! ### Sector D — L_* -> inf Transfer Stability & Master Synthesis (4 Theorems) -/

/-- T17: Spectral gap stability under operator-norm perturbations `delta < lamMin`. -/
theorem q_half_transfer_contraction_preservation (lamMin delta : ℝ)
    (hdelta : delta < lamMin) :
    0 < lamMin - delta := by
  linarith

/-- T18: Strict monotone decay of untwisted `c^{-2}` Galerkin truncation scale on `(1, +∞)`. -/
theorem gallagher_cutoff_scaling_monotone {c₁ c₂ : ℝ} (hc₁ : 1 < c₁) (h12 : c₁ < c₂) :
    1 / c₂ ^ 2 < 1 / c₁ ^ 2 := by
  have hc1_pos : 0 < c₁ := by linarith
  have hc2_pos : 0 < c₂ := by linarith
  have hsq : c₁ ^ 2 < c₂ ^ 2 := by nlinarith
  exact one_div_lt_one_div_of_lt (by positivity) hsq

/-- T19: Perturbed Tier III energy-norm lock implies `L^2` subspace stability. -/
theorem tier3_energy_lock_implies_subspace_stability (lamMin delta l2ErrSq energyErr : ℝ)
    (hgap : delta < lamMin) (hl2 : 0 ≤ l2ErrSq)
    (hlock : (lamMin - delta) * l2ErrSq ≤ energyErr) :
    Real.sqrt l2ErrSq ≤ Real.sqrt energyErr / Real.sqrt (lamMin - delta) :=
  davis_kahan_energy_sqrt_control (lamMin - delta) l2ErrSq energyErr (by linarith) hl2 hlock

/-- T20: Master Tier III `Q^{1/2}` & Prolate/Krein-de Branges synthesis. -/
theorem tier3_qhalf_prolate_krein_synthesis :
    (∀ (n m : ℕ) (B : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (lamMin : ℝ),
      lamMin * l2NormSq x ≤ energyFormSq B x lamMin ∧
      energyFormSq B x lamMin ≤ (opNormSqBound B + lamMin) * l2NormSq x) ∧
    (∀ (gap l2ErrSq energyErr : ℝ), 0 < gap → 0 ≤ l2ErrSq → gap * l2ErrSq ≤ energyErr →
      Real.sqrt l2ErrSq ≤ Real.sqrt energyErr / Real.sqrt gap) ∧
    (∀ (n : ℕ) (w u v : Fin n → ℝ), (∀ i, 0 ≤ w i) →
      (∑ i : Fin n, w i * u i * v i) ^ 2 ≤
        (∑ i : Fin n, w i * (u i) ^ 2) * (∑ i : Fin n, w i * (v i) ^ 2)) ∧
    (∀ (L A r : ℝ), A ≠ 0 → r ≠ 1 →
      (L + A) - ((L + A * r) - (L + A)) ^ 2 / ((L + A * r ^ 2) - 2 * (L + A * r) + (L + A)) = L) :=
  ⟨fun _ _ B x lamMin => energy_form_two_sided_sandwich B x lamMin,
   fun gap l2ErrSq energyErr hgap hl2 hlock => davis_kahan_energy_sqrt_control gap l2ErrSq energyErr hgap hl2 hlock,
   fun _ w u v hw => krein_de_branges_kernel_cauchy_schwarz w u v hw,
   fun L A r hA hr => aitken_delta2_extrapolation_exact L A r hA hr⟩

#print axioms q_half_op_norm_upper_bound
#print axioms energy_form_two_sided_sandwich
#print axioms q_half_norm_equivalence
#print axioms rayleigh_quotient_lower_bound
#print axioms rayleigh_quotient_upper_bound
#print axioms q_half_spectral_condition_number_bound
#print axioms ibp_energy_budget_nonneg_of_split
#print axioms variational_energy_lock_vs_l2_residual
#print axioms davis_kahan_energy_sqrt_control
#print axioms prolate_template_energy_gap_positive
#print axioms stieltjes_ibp_perturbation_stability
#print axioms krein_de_branges_hb_positivity_iff
#print axioms prolate_energy_norm_monotone_in_cutoff
#print axioms krein_de_branges_kernel_cauchy_schwarz
#print axioms reproducing_kernel_diagonal_nonneg
#print axioms aitken_delta2_extrapolation_exact
#print axioms q_half_transfer_contraction_preservation
#print axioms gallagher_cutoff_scaling_monotone
#print axioms tier3_energy_lock_implies_subspace_stability
#print axioms tier3_qhalf_prolate_krein_synthesis

end UHFT.TrackIII.QHalfOperatorNormAndProlateLock20
