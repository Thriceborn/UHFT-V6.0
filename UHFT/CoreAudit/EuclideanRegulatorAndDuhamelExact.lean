import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

namespace UHFT.CoreAudit

/-- Entire-function Euclidean UV regulator F(z / M²) = exp(−z / M²). -/
noncomputable def euclidRegulator (M : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-z / (M : ℂ) ^ 2)

/-- Momentum-space regulated propagator Π(z) = exp(−z / M²) / z. -/
noncomputable def euclidPropagator (M : ℝ) (z : ℂ) : ℂ :=
  euclidRegulator M z / z

/-- Actual complex-analytic residue limit: lim_{z → 0, z ≠ 0} z · Π(z) = 1.
    Scope: Euclidean / tempered momentum-space pole-freedom ONLY (Woodard-compliant). -/
theorem propagator_residue_limit (M : ℝ) :
    Filter.Tendsto (fun z : ℂ => z * euclidPropagator M z)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 1) := by
  have hcont : Continuous (euclidRegulator M) := by
    unfold euclidRegulator
    exact Complex.continuous_exp.comp (continuous_neg.div_const _)
  have h0 : euclidRegulator M 0 = 1 := by
    unfold euclidRegulator
    rw [neg_zero, zero_div, Complex.exp_zero]
  have htend : Filter.Tendsto (euclidRegulator M) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 1) := by
    simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzne : z ≠ 0 := by simpa using hz
  unfold euclidPropagator
  exact (mul_div_cancel₀ (euclidRegulator M z) hzne).symm

/-- Woodard (arXiv:2602.16190v2) Real-Time Obstruction Certificate:
    For any nonlocality timescale T > 0 and any exponential rate C ∈ ℝ, the real-time
    position-space kernel mode exp(t² / (4T²)) strictly dominates exp(C t) once t > max(0, 4 C T²). -/
theorem woodard_superexponential_dominance {T C t : ℝ} (hT : 0 < T)
    (ht0 : 0 < t) (ht : 4 * C * T ^ 2 < t) :
    Real.exp (C * t) < Real.exp (t ^ 2 / (4 * T ^ 2)) := by
  let _ := ht0
  rw [Real.exp_lt_exp]
  have h4T2 : 0 < 4 * T ^ 2 := by positivity
  rw [lt_div_iff₀ h4T2]
  nlinarith

/-- Canonical symmetric and antisymmetric (torsion) parts of an affine connection tensor Γ. -/
noncomputable def connSymPart {n : Type*} (Γ : n → n → n → ℝ) (l a b : n) : ℝ :=
  (Γ l a b + Γ l b a) / 2

noncomputable def connAntiPart {n : Type*} (Γ : n → n → n → ℝ) (l a b : n) : ℝ :=
  (Γ l a b - Γ l b a) / 2

theorem connection_canonical_decomp {n : Type*} (Γ : n → n → n → ℝ) (l a b : n) :
    Γ l a b = connSymPart Γ l a b + connAntiPart Γ l a b := by
  unfold connSymPart connAntiPart
  ring

theorem connAntiPart_eq_zero_iff_symmetric {n : Type*} (Γ : n → n → n → ℝ) :
    (∀ l a b, connAntiPart Γ l a b = 0) ↔ (∀ l a b, Γ l a b = Γ l b a) := by
  unfold connAntiPart
  constructor
  · intro h l a b; linarith [h l a b]
  · intro h l a b; linarith [h l a b]

/-- Gevrey-1 Duhamel majorant term a_k = (C^k · k! · Λ^{2k}) / ((k+1)! · M^{2k}). -/
noncomputable def gevreyTerm (C Λ M : ℝ) (k : ℕ) : ℝ :=
  (C ^ k * (Nat.factorial k : ℝ) * (Λ ^ 2) ^ k) /
    ((Nat.factorial (k + 1) : ℝ) * (M ^ 2) ^ k)

lemma gevreyTerm_eq (C Λ M : ℝ) (hM : M ≠ 0) (k : ℕ) :
    gevreyTerm C Λ M k = (C * Λ ^ 2 / M ^ 2) ^ k / ((k : ℝ) + 1) := by
  unfold gevreyTerm
  rw [Nat.factorial_succ]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hM2 : (M ^ 2) ^ k ≠ 0 := pow_ne_zero k (pow_ne_zero 2 hM)
  push_cast
  rw [div_pow, mul_pow]
  field_simp [hfac, hk1, hM2]

lemma gevreyTerm_nonneg {C Λ M : ℝ} (hC : 0 ≤ C) (hM : 0 < M) (k : ℕ) :
    0 ≤ gevreyTerm C Λ M k := by
  rw [gevreyTerm_eq C Λ M (ne_of_gt hM)]
  positivity

lemma gevreyTerm_le_geom {C Λ M : ℝ} (hC : 0 ≤ C) (hM : 0 < M) (k : ℕ) :
    gevreyTerm C Λ M k ≤ (C * Λ ^ 2 / M ^ 2) ^ k := by
  let _ := hC
  rw [gevreyTerm_eq C Λ M (ne_of_gt hM)]
  have hnum : 0 ≤ (C * Λ ^ 2 / M ^ 2) ^ k := by positivity
  have hden : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact div_le_self hnum hden

/-- Infinite-series Summability of the Gevrey-1 Duhamel majorant for C Λ² < M². -/
theorem gevrey_duhamel_summable {C Λ M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hbound : C * Λ ^ 2 < M ^ 2) :
    Summable (gevreyTerm C Λ M) := by
  have hr0 : 0 ≤ C * Λ ^ 2 / M ^ 2 := by positivity
  have hr1 : C * Λ ^ 2 / M ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hM)).mpr hbound
  exact Summable.of_nonneg_of_le (gevreyTerm_nonneg hC hM) (gevreyTerm_le_geom hC hM)
    (summable_geometric_of_lt_one hr0 hr1)

/-- Exact infinite-series upper bound on the Gevrey-1 Duhamel majorant. -/
theorem gevrey_duhamel_tsum_le {C Λ M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hbound : C * Λ ^ 2 < M ^ 2) :
    (∑' k : ℕ, gevreyTerm C Λ M k) ≤ (1 - C * Λ ^ 2 / M ^ 2)⁻¹ := by
  have hr0 : 0 ≤ C * Λ ^ 2 / M ^ 2 := by positivity
  have hr1 : C * Λ ^ 2 / M ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hM)).mpr hbound
  have hs1 := (gevrey_duhamel_summable hC hM hbound).hasSum.tendsto_sum_nat
  have hs2 := (summable_geometric_of_lt_one hr0 hr1).hasSum.tendsto_sum_nat
  have hle_sum : ∀ n : ℕ, (∑ k ∈ Finset.range n, gevreyTerm C Λ M k) ≤
      ∑ k ∈ Finset.range n, (C * Λ ^ 2 / M ^ 2) ^ k := fun n =>
    Finset.sum_le_sum (fun k _ => gevreyTerm_le_geom hC hM k)
  have htsum : (∑' k : ℕ, gevreyTerm C Λ M k) ≤ ∑' k : ℕ, (C * Λ ^ 2 / M ^ 2) ^ k :=
    le_of_tendsto_of_tendsto' hs1 hs2 hle_sum
  calc
    (∑' k : ℕ, gevreyTerm C Λ M k)
        ≤ ∑' k : ℕ, (C * Λ ^ 2 / M ^ 2) ^ k := htsum
    _ = (1 - C * Λ ^ 2 / M ^ 2)⁻¹ := tsum_geometric_of_lt_one hr0 hr1

#print axioms propagator_residue_limit
#print axioms woodard_superexponential_dominance
#print axioms connection_canonical_decomp
#print axioms gevrey_duhamel_summable
#print axioms gevrey_duhamel_tsum_le

end UHFT.CoreAudit
