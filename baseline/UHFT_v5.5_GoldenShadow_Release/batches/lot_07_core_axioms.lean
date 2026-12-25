import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-! ## UHFT Core Axioms I–VI — Lot 07 (Locked Statements + Proof Bodies)

Finite-dimensional algebraic and spectral cores of UHFT Axioms I–VI,
using only standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace UHFT.CoreAxioms

/-- Axiom I (Holoreversal Real-Slice Projection):
On the real slice (y = 0), complex conjugation z ↦ conj z leaves z invariant
and the holoreversal inversion r' = R0^2 / r preserves strict positivity. -/
theorem axiom1_holoreversal_real_slice_and_inversion
    (z : ℂ) (R0 r : ℝ) (hy : z.im = 0) (hR : 0 < R0) (hr : 0 < r) :
    starRingEnd ℂ z = z ∧ 0 < R0 ^ 2 / r := by
  constructor
  · apply Complex.ext
    · simp
    · simp [hy]
  · positivity

/-- Axiom II (Balanced–Imbalanced Equilibrium):
For a symmetric quartic potential V(φ) = λ * (φ^2 - v^2)^2 with λ > 0 and
v ≠ 0, the off-center vacuum φ = v achieves V(v) = 0 while the symmetric
origin φ = 0 sits at strictly positive energy V(0) > 0. -/
theorem axiom2_off_center_equilibrium_lower_than_origin
    (lam v : ℝ) (hlam : 0 < lam) (hv : v ≠ 0) :
    lam * (v ^ 2 - v ^ 2) ^ 2 = 0 ∧ 0 < lam * (0 ^ 2 - v ^ 2) ^ 2 := by
  constructor
  · ring
  · have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
    have h0 : lam * (0 ^ 2 - v ^ 2) ^ 2 = lam * v ^ 4 := by ring
    rw [h0]
    positivity

/-- Axiom III (Submanifold Envelope Projection):
Any linear projection P on a real vector space V (P ∘ₗ P = P) maps every
ambient vector x onto the invariant submanifold and annihilates its
transverse residual (x - P x). -/
theorem axiom3_submanifold_projection_annihilates_residual
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : V →ₗ[ℝ] V) (hP : P.comp P = P) (x : V) :
    P (P x) = P x ∧ P (x - P x) = 0 := by
  have hPP : P (P x) = P x := by
    have := LinearMap.congr_fun hP x
    simpa [LinearMap.comp_apply] using this
  constructor
  · exact hPP
  · rw [map_sub, hPP, sub_self]

/-- Axiom IV (Scale-Invariant Self-Similarity):
Any homogeneous observable f of degree d > 0 (f(k·x) = k^d · f(x)) preserves
dimensionless ratios under positive rescaling k > 0. -/
theorem axiom4_homogeneous_ratio_scale_invariant
    (f : ℝ → ℝ) (d : ℕ) (k x y : ℝ)
    (hk : 0 < k) (hfy : f y ≠ 0)
    (h_hom : ∀ s t : ℝ, 0 < s → f (s * t) = s ^ d * f t) :
    f (k * x) / f (k * y) = f x / f y := by
  rw [h_hom k x hk, h_hom k y hk]
  have hk_pow : (k ^ d : ℝ) ≠ 0 := pow_ne_zero d hk.ne'
  field_simp [hk_pow, hfy]

/-- Axiom V (ℤ₃ Phase-Singularity Balance):
Any primitive cube root of unity ω : ℂ (ω^3 = 1 and ω ≠ 1) enforces exact
three-phase core cancellation 1 + ω + ω^2 = 0. -/
theorem axiom5_z3_phase_cancellation
    (ω : ℂ) (h3 : ω ^ 3 = 1) (hne : ω ≠ 1) :
    1 + ω + ω ^ 2 = 0 := by
  have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
    calc
      (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
      _ = 1 - 1 := by rw [h3]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfac with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hne
  · exact h0

/-- Axiom VI (D₃h Discrete Laplacian Symmetry & Constant Zero Mode):
For any symmetric 3-regular adjacency matrix A on Fin 26, the combinatorial
Laplacian L = 3 • 1 - A is symmetric and annihilates the uniform mode. -/
theorem axiom6_c26_laplacian_symm_and_zero_mode
    (A : Matrix (Fin 26) (Fin 26) ℝ)
    (h_symm : A.transpose = A)
    (h_deg : ∀ i : Fin 26, (∑ j : Fin 26, A i j) = 3) :
    let L : Matrix (Fin 26) (Fin 26) ℝ := (3 : ℝ) • (1 : Matrix (Fin 26) (Fin 26) ℝ) - A
    L.transpose = L ∧ (∀ i : Fin 26, (∑ j : Fin 26, L i j) = 0) := by
  intro L
  constructor
  · dsimp [L]
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, h_symm]
  · intro i
    dsimp [L]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin 26, (3 : ℝ) * (if i = j then (1 : ℝ) else 0)) = 3 := by
      rw [← Finset.mul_sum]
      simp
    rw [h1, h_deg i, sub_self]

#print axioms axiom1_holoreversal_real_slice_and_inversion
#print axioms axiom2_off_center_equilibrium_lower_than_origin
#print axioms axiom3_submanifold_projection_annihilates_residual
#print axioms axiom4_homogeneous_ratio_scale_invariant
#print axioms axiom5_z3_phase_cancellation
#print axioms axiom6_c26_laplacian_symm_and_zero_mode

end UHFT.CoreAxioms
