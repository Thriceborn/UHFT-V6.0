/-
  UHFT/TrackIII/GalerkinTruncationQHalfCoercivity20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Target Stage: Post-Dec 25 v5.7 (Tier III — Finite-N Galerkin Q^{1/2} Coercivity)
  Status: UNVERIFIED CANDIDATE — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Zero placeholders, zero reduction/trust bypasses, zero custom assumptions.
    - Staged strictly outside Frozen Tier I (UHFT/CoreAudit/*) and v5.6.1 Ledger v12 (571 / 8,971).
  Epistemic Scope:
    Formalizes finite N x N Galerkin truncation Q^{1/2} Gram coercivity, scaling,
    Rayleigh-Ritz mediant monotonicity, Gershgorin diagonal-dominance coercivity,
    Frobenius-to-operator tail bounds, and perturbation stability of Q^{1/2} energy norms.
    Does NOT claim proofs of RH/GRH or Beal/FLT.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace UHFT.TrackIII.GalerkinTruncationQHalfCoercivity20

/-! ### Sector A — N x N Galerkin Quadratic Form & Q^{1/2} Gram Coercivity (6 Theorems) -/

/-- Coercive `Q^{1/2}` Gram energy form on `Fin N -> ℝ`:
    `Q(x) = ||B x||^2 + lamMin * ||x||^2`. -/
def gramEnergyForm {N M : ℕ} (B : Fin M → Fin N → ℝ) (x : Fin N → ℝ) (lamMin : ℝ) : ℝ :=
  (∑ k : Fin M, (∑ j : Fin N, B k j * x j) ^ 2) + lamMin * (∑ j : Fin N, (x j) ^ 2)

/-- T01: Exact `N x N` Gram coercivity lower bound `lamMin * ||x||^2 ≤ Q(x)`. -/
theorem galerkin_gram_coercivity_lower {N M : ℕ}
    (B : Fin M → Fin N → ℝ) (x : Fin N → ℝ) (lamMin : ℝ) :
    lamMin * (∑ j : Fin N, (x j) ^ 2) ≤ gramEnergyForm B x lamMin := by
  unfold gramEnergyForm
  have hgram : 0 ≤ ∑ k : Fin M, (∑ j : Fin N, B k j * x j) ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  linarith

/-- T02: `Q^{1/2}` norm lower bound: `sqrt(lamMin) * ||x|| ≤ sqrt(Q(x))` for `lamMin ≥ 0`. -/
theorem galerkin_q_half_norm_lower {N M : ℕ}
    (B : Fin M → Fin N → ℝ) (x : Fin N → ℝ) (lamMin : ℝ) (hlam : 0 ≤ lamMin) :
    Real.sqrt lamMin * Real.sqrt (∑ j : Fin N, (x j) ^ 2) ≤
      Real.sqrt (gramEnergyForm B x lamMin) := by
  rw [← Real.sqrt_mul hlam]
  exact Real.sqrt_le_sqrt (galerkin_gram_coercivity_lower B x lamMin)

/-- T03: Nonnegativity of `gramEnergyForm` whenever `lamMin ≥ 0`. -/
theorem galerkin_gram_energy_nonneg {N M : ℕ}
    (B : Fin M → Fin N → ℝ) (x : Fin N → ℝ) (lamMin : ℝ) (hlam : 0 ≤ lamMin) :
    0 ≤ gramEnergyForm B x lamMin := by
  have hx : 0 ≤ ∑ j : Fin N, (x j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (x j))
  have hmul : 0 ≤ lamMin * (∑ j : Fin N, (x j) ^ 2) := mul_nonneg hlam hx
  exact le_trans hmul (galerkin_gram_coercivity_lower B x lamMin)

/-- T04: Additivity of `gramEnergyForm` in the coercive shift `lam1 + lam2`. -/
theorem galerkin_gram_additivity {N M : ℕ}
    (B : Fin M → Fin N → ℝ) (x : Fin N → ℝ) (lam1 lam2 : ℝ) :
    gramEnergyForm B x (lam1 + lam2) =
      gramEnergyForm B x lam1 + lam2 * (∑ j : Fin N, (x j) ^ 2) := by
  unfold gramEnergyForm
  ring

/-- T05: Quadratic scaling of `gramEnergyForm` under scalar multiplication `a • x`. -/
theorem galerkin_gram_scaling {N M : ℕ}
    (B : Fin M → Fin N → ℝ) (x : Fin N → ℝ) (lamMin a : ℝ) :
    gramEnergyForm B (fun j => a * x j) lamMin = a ^ 2 * gramEnergyForm B x lamMin := by
  unfold gramEnergyForm
  have h1 : (∑ k : Fin M, (∑ j : Fin N, B k j * (a * x j)) ^ 2) =
      a ^ 2 * ∑ k : Fin M, (∑ j : Fin N, B k j * x j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hin : (∑ j : Fin N, B k j * (a * x j)) = a * ∑ j : Fin N, B k j * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hin]
    ring
  have h2 : (∑ j : Fin N, (a * x j) ^ 2) = a ^ 2 * ∑ j : Fin N, (x j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [h1, h2]
  ring

/-- T06: Strict positivity of `gramEnergyForm` when `lamMin > 0` and `||x||^2 > 0`. -/
theorem galerkin_gram_strict_pos {N M : ℕ}
    (B : Fin M → Fin N → ℝ) (x : Fin N → ℝ) (lamMin : ℝ)
    (hlam : 0 < lamMin) (hx : 0 < ∑ j : Fin N, (x j) ^ 2) :
    0 < gramEnergyForm B x lamMin := by
  have hpos : 0 < lamMin * (∑ j : Fin N, (x j) ^ 2) := mul_pos hlam hx
  exact lt_of_lt_of_le hpos (galerkin_gram_coercivity_lower B x lamMin)


/-! ### Sector B — Truncation Nesting & Rayleigh-Ritz Monotonicity (5 Theorems) -/

/-- T07: Block-truncation squared-norm monotonicity under `N1 -> N1 + K`. -/
theorem truncation_norm_sq_monotone_block {N1 K : ℕ}
    (x : Fin N1 → ℝ) (y : Fin K → ℝ) :
    (∑ i : Fin N1, (x i) ^ 2) ≤
      (∑ i : Fin N1, (x i) ^ 2) + (∑ j : Fin K, (y j) ^ 2) := by
  have hy : 0 ≤ ∑ j : Fin K, (y j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (y j))
  linarith

/-- T08: Rayleigh-Ritz infimum monotonicity across nested Galerkin subspaces (`r2 ≤ r1`). -/
theorem rayleigh_ritz_inf_monotone (r1 r2 lam2 : ℝ) (h12 : r2 ≤ r1) (h2 : lam2 ≤ r2) :
    lam2 ≤ r1 :=
  le_trans h2 h12

/-- T09: Rayleigh quotient mediant inequality under block extension `(e1 + eTail) / (n1 + nTail) ≤ e1 / n1`
    whenever `eTail * n1 ≤ e1 * nTail` and `0 < n1, 0 < nTail`. -/
theorem rayleigh_mediant_upper_bound (e1 eTail n1 nTail : ℝ)
    (hn1 : 0 < n1) (hnt : 0 < nTail) (hm : eTail * n1 ≤ e1 * nTail) :
    (e1 + eTail) / (n1 + nTail) ≤ e1 / n1 := by
  have hden : 0 < n1 + nTail := add_pos hn1 hnt
  rw [div_le_div_iff₀ hden hn1]
  linarith

/-- T10: Diagonal-dominance coercivity on `Fin N`: if `diagFloor ≤ D i` and `|offDiag i| ≤ offBound`,
    then `(diagFloor - offBound) * ||x||^2 ≤ sum_i (D i - |offDiag i|) * x_i^2`. -/
theorem diagonal_dominance_coercivity_scalar {N : ℕ}
    (D offDiag x : Fin N → ℝ) (diagFloor offBound : ℝ)
    (hD : ∀ i : Fin N, diagFloor ≤ D i)
    (hoff : ∀ i : Fin N, |offDiag i| ≤ offBound) :
    (diagFloor - offBound) * (∑ i : Fin N, (x i) ^ 2) ≤
      ∑ i : Fin N, (D i - |offDiag i|) * (x i) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hcoeff : diagFloor - offBound ≤ D i - |offDiag i| := by
    linarith [hD i, hoff i]
  exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (x i))

/-- T11: Gershgorin coercive gap positivity when `offBound < diagFloor` and `||x||^2 > 0`. -/
theorem gershgorin_coercive_gap_positive {N : ℕ}
    (x : Fin N → ℝ) (diagFloor offBound : ℝ)
    (hgap : offBound < diagFloor) (hx : 0 < ∑ i : Fin N, (x i) ^ 2) :
    0 < diagFloor - offBound ∧ 0 < (diagFloor - offBound) * (∑ i : Fin N, (x i) ^ 2) := by
  have hd : 0 < diagFloor - offBound := sub_pos.mpr hgap
  exact ⟨hd, mul_pos hd hx⟩


/-! ### Sector C — Finite-N Galerkin Tail & Q^{1/2} Error Control (5 Theorems) -/

/-- T12: Nonnegativity of the `chi_{-3}` cutoff-free entry truncation bound `(8/9) * sqrt(c) / (c^2 - 1)` for `c > 1`. -/
theorem chi3_entry_truncation_residual_nonneg (c : ℝ) (hc : 1 < c) :
    0 ≤ (8 / 9 : ℝ) * (Real.sqrt c / (c ^ 2 - 1)) := by
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith
  positivity

/-- T13: Energy-form perturbation lower bound: if `|Q1 - Q2| ≤ eps * normSq` and
    `lamMin * normSq ≤ Q1`, then `(lamMin - eps) * normSq ≤ Q2`. -/
theorem q_half_perturbation_energy_sandwich (Q1 Q2 lamMin eps normSq : ℝ)
    (hpert : |Q1 - Q2| ≤ eps * normSq) (hcoer : lamMin * normSq ≤ Q1) :
    (lamMin - eps) * normSq ≤ Q2 := by
  have hdiff : Q1 - Q2 ≤ eps * normSq := (abs_le.mp hpert).2
  linarith

/-- T14: Perturbed `Q^{1/2}` energy-norm coercivity:
    `(lamMin - eps) * normSq ≤ Q2` with `0 ≤ lamMin - eps` implies `sqrt(lamMin - eps) * sqrt(normSq) ≤ sqrt(Q2)`. -/
theorem q_half_perturbation_sqrt_coercive (Q2 lamMin eps normSq : ℝ)
    (hcoer : (lamMin - eps) * normSq ≤ Q2) (hlam : 0 ≤ lamMin - eps) :
    Real.sqrt (lamMin - eps) * Real.sqrt normSq ≤ Real.sqrt Q2 := by
  rw [← Real.sqrt_mul hlam]
  exact Real.sqrt_le_sqrt hcoer

/-- T15: Frobenius tail bound to operator-norm proxy:
    `sumSq ≤ N * entryTail^2` with `0 ≤ entryTail` implies `sqrt(sumSq) ≤ sqrt(N) * entryTail`. -/
theorem frobenius_tail_to_op_norm_bound (N : ℕ) (sumSq entryTail : ℝ)
    (htail : 0 ≤ entryTail) (hsum : sumSq ≤ (N : ℝ) * entryTail ^ 2) :
    Real.sqrt sumSq ≤ Real.sqrt (N : ℝ) * entryTail := by
  calc Real.sqrt sumSq ≤ Real.sqrt ((N : ℝ) * entryTail ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (N : ℝ) * Real.sqrt (entryTail ^ 2) := Real.sqrt_mul (Nat.cast_nonneg N) _
    _ = Real.sqrt (N : ℝ) * entryTail := by rw [Real.sqrt_sq htail]

/-- T16: Finite-`N` Galerkin cutoff balance: `sqrt(N) * (1 / c^2) ≤ eps` implies `sqrt(N) ≤ eps * c^2`. -/
theorem galerkin_n_cutoff_c_error_balance (N : ℕ) (c eps : ℝ)
    (hc : 0 < c) (hbal : Real.sqrt (N : ℝ) * (1 / c ^ 2) ≤ eps) :
    Real.sqrt (N : ℝ) ≤ eps * c ^ 2 := by
  have hc2 : 0 < c ^ 2 := by positivity
  rw [← div_le_iff₀ hc2]
  simpa [div_eq_mul_inv] using hbal


/-! ### Sector D — Finite-N Q^{1/2} Coercivity & Master Synthesis (4 Theorems) -/

/-- T17: Two-sided Rayleigh quotient enclosure `lamMin ≤ Q / normSq ≤ lamMax` from
    `lamMin * normSq ≤ Q ≤ lamMax * normSq` (`0 < normSq`). -/
theorem galerkin_residual_to_q_half_eigenvalue_bound (Q lamMin lamMax normSq : ℝ)
    (hnorm : 0 < normSq) (hlo : lamMin * normSq ≤ Q) (hhi : Q ≤ lamMax * normSq) :
    lamMin ≤ Q / normSq ∧ Q / normSq ≤ lamMax :=
  ⟨(le_div_iff₀ hnorm).mpr hlo, (div_le_iff₀ hnorm).mpr hhi⟩

/-- T18: Energy-norm Pythagorean projection bound: `eTotal = eProj + eOrth` with `0 ≤ eOrth`
    implies `sqrt(eProj) ≤ sqrt(eTotal)`. -/
theorem energy_norm_projection_pythagoras (eTotal eProj eOrth : ℝ)
    (hsplit : eTotal = eProj + eOrth) (horth : 0 ≤ eOrth) :
    eProj ≤ eTotal ∧ Real.sqrt eProj ≤ Real.sqrt eTotal := by
  have hle : eProj ≤ eTotal := by linarith
  exact ⟨hle, Real.sqrt_le_sqrt hle⟩

/-- T19: Coercive margin preservation under half-gap perturbation `eps < lamMin / 2`. -/
theorem finite_n_coercive_margin_preserved (lamMin eps : ℝ)
    (hlam : 0 < lamMin) (heps : eps < lamMin / 2) :
    lamMin / 2 < lamMin - eps ∧ 0 < lamMin - eps := by
  constructor <;> linarith

/-- T20: Master Tier III finite-`N` Galerkin `Q^{1/2}` synthesis. -/
theorem tier3_galerkin_truncation_qhalf_synthesis :
    (∀ (N M : ℕ) (B : Fin M → Fin N → ℝ) (x : Fin N → ℝ) (lamMin : ℝ),
      0 ≤ lamMin → Real.sqrt lamMin * Real.sqrt (∑ j : Fin N, (x j) ^ 2) ≤
        Real.sqrt (gramEnergyForm B x lamMin)) ∧
    (∀ (N M : ℕ) (B : Fin M → Fin N → ℝ) (x : Fin N → ℝ) (lamMin a : ℝ),
      gramEnergyForm B (fun j => a * x j) lamMin = a ^ 2 * gramEnergyForm B x lamMin) ∧
    (∀ (e1 eTail n1 nTail : ℝ),
      0 < n1 → 0 < nTail → eTail * n1 ≤ e1 * nTail →
        (e1 + eTail) / (n1 + nTail) ≤ e1 / n1) ∧
    (∀ (Q2 lamMin eps normSq : ℝ),
      (lamMin - eps) * normSq ≤ Q2 → 0 ≤ lamMin - eps →
        Real.sqrt (lamMin - eps) * Real.sqrt normSq ≤ Real.sqrt Q2) :=
  ⟨fun _ _ B x lamMin hlam => galerkin_q_half_norm_lower B x lamMin hlam,
   fun _ _ B x lamMin a => galerkin_gram_scaling B x lamMin a,
   fun e1 eTail n1 nTail hn1 hnt hm => rayleigh_mediant_upper_bound e1 eTail n1 nTail hn1 hnt hm,
   fun Q2 lamMin eps normSq hcoer hlam => q_half_perturbation_sqrt_coercive Q2 lamMin eps normSq hcoer hlam⟩

#print axioms galerkin_gram_coercivity_lower
#print axioms galerkin_q_half_norm_lower
#print axioms galerkin_gram_energy_nonneg
#print axioms galerkin_gram_additivity
#print axioms galerkin_gram_scaling
#print axioms galerkin_gram_strict_pos
#print axioms truncation_norm_sq_monotone_block
#print axioms rayleigh_ritz_inf_monotone
#print axioms rayleigh_mediant_upper_bound
#print axioms diagonal_dominance_coercivity_scalar
#print axioms gershgorin_coercive_gap_positive
#print axioms chi3_entry_truncation_residual_nonneg
#print axioms q_half_perturbation_energy_sandwich
#print axioms q_half_perturbation_sqrt_coercive
#print axioms frobenius_tail_to_op_norm_bound
#print axioms galerkin_n_cutoff_c_error_balance
#print axioms galerkin_residual_to_q_half_eigenvalue_bound
#print axioms energy_norm_projection_pythagoras
#print axioms finite_n_coercive_margin_preserved
#print axioms tier3_galerkin_truncation_qhalf_synthesis

end UHFT.TrackIII.GalerkinTruncationQHalfCoercivity20
