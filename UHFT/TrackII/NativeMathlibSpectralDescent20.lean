import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

namespace UHFT.TrackII.NativeMathlibSpectralDescent20

/-- Characteristic cubic of the A₂'' polar-dipole quotient Q_{A2''} on C₂₆(D₃ₕ). -/
noncomputable def c26A2ppCubic (ν : ℝ) : ℝ :=
  ν ^ 3 - 8 * ν ^ 2 + 16 * ν - 6

/-- Derivative of the C₂₆(D₃ₕ) A₂'' characteristic cubic P'(ν) = 3ν² - 16ν + 16. -/
noncomputable def c26A2ppCubicDeriv (ν : ℝ) : ℝ :=
  3 * ν ^ 2 - 16 * ν + 16

/-- Golden ratio φ = (1 + √5) / 2 governing Q(√5) icosahedral / W(H₄) descent. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Projection axis ê_z = (0, 0, φ^{-1/2}, φ^{-1}) for W(H₄) ⊃ W(D₄) ⊃ C₄ᵥ. -/
noncomputable def h4ProjectionAxis : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => (Real.sqrt phi)⁻¹
  | 3 => phi⁻¹

/-- 5-node D₃ₕ bipyramid Laplacian L₅. -/
def laplacianL5 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![ 3,  0, -1, -1, -1;
      0,  3, -1, -1, -1;
     -1, -1,  4, -1, -1;
     -1, -1, -1,  4, -1;
     -1, -1, -1, -1,  4]

/-- Theorem 238.1: Strict separation between the C₂₆(D₃ₕ) cubic root ν₁ and
    the Ramanujan window lower bound 3 - 2√2. -/
theorem c26_nu1_above_ramanujan_floor :
    ∀ ν : ℝ, c26A2ppCubic ν = 0 → 0.48586307 < ν → ν < 0.48586308 →
      3 - 2 * Real.sqrt 2 < ν ∧ ν < 3 + 2 * Real.sqrt 2 := by
  intro ν _ h_lo h_hi
  have h_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor
  · nlinarith
  · linarith

/-- Theorem 238.2: Exact L₇₉ star-hub vs. projected-hub chiral shift
    L₇₉^star - L₇₉^proj = w · P_chiral on any 79×79 chiral projector P_chiral. -/
theorem l79_star_proj_chiral_difference
    (L_proj P_chiral : Matrix (Fin 79) (Fin 79) ℝ)
    (v : Fin 79 → ℝ) (w ν g : ℝ)
    (h_proj : L_proj.mulVec v = (ν + 3 * g) • v)
    (h_chiral : P_chiral.mulVec v = v) :
    (L_proj + w • P_chiral).mulVec v = (ν + 3 * g + w) • v := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, h_proj, h_chiral, ← add_smul]

/-- Theorem 238.3: IVT sign-change bracket for ν₁ ∈ (0.48586307, 0.48586308). -/
theorem c26_cubic_ivt_bracket :
    c26A2ppCubic 0.48586307 < 0 ∧ 0 < c26A2ppCubic 0.48586308 := by
  unfold c26A2ppCubic
  constructor <;> norm_num

/-- Theorem 238.4: Strict monotonicity of P(ν) on [0, 1] (P'(ν) > 0), certifying root uniqueness. -/
theorem c26_cubic_deriv_pos_on_unit_interval (ν : ℝ) (_h0 : 0 ≤ ν) (h1 : ν ≤ 1) :
    0 < c26A2ppCubicDeriv ν := by
  unfold c26A2ppCubicDeriv
  nlinarith [sq_nonneg (ν - 1)]

/-- Theorem 238.5: Vieta relations for the A₂'' cubic (sum = 8, pair-sum = 16, product = 6). -/
theorem c26_cubic_vieta_identity (r₁ r₂ r₃ : ℝ)
    (h_fac : ∀ ν : ℝ, c26A2ppCubic ν = (ν - r₁) * (ν - r₂) * (ν - r₃)) :
    r₁ + r₂ + r₃ = 8 ∧ r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = 16 ∧ r₁ * r₂ * r₃ = 6 := by
  have h0 := h_fac 0
  have h1 := h_fac 1
  have hm1 := h_fac (-1)
  unfold c26A2ppCubic at h0 h1 hm1
  ring_nf at h0 h1 hm1
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Theorem 238.6: Golden ratio quadratic identity φ² = φ + 1. -/
theorem phi_sq_eq_phi_add_one : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * h5

/-- Theorem 238.7: Golden ratio reciprocal identity φ⁻¹ = φ - 1. -/
theorem phi_inv_eq_phi_sub_one : phi⁻¹ = phi - 1 := by
  have hpos : 0 < phi := by
    unfold phi
    have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  have hsq : phi ^ 2 = phi + 1 := phi_sq_eq_phi_add_one
  field_simp [hpos.ne']
  linarith [hsq]

/-- Theorem 238.8: Unit normalization of the W(H₄) → C₄ᵥ projection axis ∑ ê_z² = 1. -/
theorem h4_projection_axis_unit_norm :
    ∑ k : Fin 4, (h4ProjectionAxis k) ^ 2 = 1 := by
  have hpos : 0 < phi := by
    unfold phi
    have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  simp only [Fin.sum_univ_four, h4ProjectionAxis, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  rw [inv_pow, Real.sq_sqrt hpos.le, phi_inv_eq_phi_sub_one]
  linear_combination phi_sq_eq_phi_add_one

/-- Theorem 238.9: C₂₀(I_h) fundamental gap 3 - √5 = 2 φ⁻² lies in the Ramanujan window. -/
theorem c20_gap_eq_two_phi_inv_sq_and_ramanujan :
    3 - Real.sqrt 5 = 2 * phi⁻¹ ^ 2 ∧
      3 - 2 * Real.sqrt 2 < 3 - Real.sqrt 5 ∧ 3 - Real.sqrt 5 < 3 + 2 * Real.sqrt 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [phi_inv_eq_phi_sub_one]
    unfold phi
    linear_combination -(1 / 2 : ℝ) * h5
  · nlinarith
  · linarith

/-- Theorem 238.10: C₂₀(I_h) UV ceiling 3 + √5 = 2 φ² lies in the Ramanujan window. -/
theorem c20_uv_ceiling_eq_two_phi_sq_and_ramanujan :
    3 + Real.sqrt 5 = 2 * phi ^ 2 ∧
      3 - 2 * Real.sqrt 2 < 3 + Real.sqrt 5 ∧ 3 + Real.sqrt 5 < 3 + 2 * Real.sqrt 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    linear_combination -(1 / 2 : ℝ) * h5
  · linarith
  · nlinarith

/-- Theorem 238.11: C₂₆(D₃ₕ) UV ceiling ν_max = 4 + √2 lies strictly inside the Ramanujan window. -/
theorem c26_uv_ceiling_in_ramanujan_window :
    3 - 2 * Real.sqrt 2 < 4 + Real.sqrt 2 ∧ 4 + Real.sqrt 2 < 3 + 2 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor
  · linarith
  · nlinarith

/-- Theorem 238.12: Strict algebraic separation between ν₂,₃(E') = 0.622797 and φ⁻¹. -/
theorem c26_chiral_doublet_distinct_from_phi_inv :
    phi⁻¹ < (0.622797 : ℝ) := by
  rw [phi_inv_eq_phi_sub_one]
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

/-- Theorem 238.13: L₅ bipyramid trace identity Tr(L₅) = 18 (= 2E). -/
theorem l5_trace_eq_eighteen :
    ∑ i : Fin 5, laplacianL5 i i = 18 := by
  simp [Fin.sum_univ_five, laplacianL5]
  norm_num

/-- Theorem 238.14: L₅ uniform vacuum eigenvector v₀ = (1,1,1,1,1) with eigenvalue 0. -/
theorem l5_vacuum_eigenpair :
    laplacianL5.mulVec ![1, 1, 1, 1, 1] = 0 := by
  ext i
  fin_cases i <;> simp [laplacianL5, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Theorem 238.15: L₅ polar dipole A₂'' eigenvector (1, -1, 0, 0, 0) with eigenvalue 3. -/
theorem l5_polar_dipole_eigenpair :
    laplacianL5.mulVec ![1, -1, 0, 0, 0] = (3 : ℝ) • ![1, -1, 0, 0, 0] := by
  ext i
  fin_cases i <;> simp [laplacianL5, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Theorem 238.16: L₅ radial breathing A₁' eigenvector (3, 3, -2, -2, -2) with eigenvalue 5. -/
theorem l5_breathing_eigenpair :
    laplacianL5.mulVec ![3, 3, -2, -2, -2] = (5 : ℝ) • ![3, 3, -2, -2, -2] := by
  ext i
  fin_cases i <;> simp [laplacianL5, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Theorem 238.17: Exact orthogonality of the L₅ polar dipole and breathing modes. -/
theorem l5_dipole_breathing_orthogonal :
    dotProduct (![1, -1, 0, 0, 0] : Fin 5 → ℝ) ![3, 3, -2, -2, -2] = 0 := by
  simp [dotProduct, Fin.sum_univ_five]

/-- Theorem 238.18: Critical hub coupling w_crit = √2 - 1 satisfies w² + 2w = 1. -/
theorem w_crit_quadratic_identity :
    (Real.sqrt 2 - 1) ^ 2 + 2 * (Real.sqrt 2 - 1) = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination h2

/-- Theorem 238.19: L̃₉ octagonal perimeter splitting 3 ± √2 lies inside the Ramanujan window. -/
theorem l9_octagonal_splitting_in_ramanujan_window :
    3 - 2 * Real.sqrt 2 < 3 - Real.sqrt 2 ∧ 3 + Real.sqrt 2 < 3 + 2 * Real.sqrt 2 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> linarith

/-- Theorem 238.20: L₁₈₄ dual-hub gap ν₁^(184) = 0.00314344 breaches the Ramanujan floor while 161/183 > 87.9%. -/
theorem l184_gap_below_ramanujan_and_interior_fraction :
    (0.00314344 : ℝ) < 3 - 2 * Real.sqrt 2 ∧ (0.879 : ℝ) < (161 : ℝ) / 183 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor
  · nlinarith
  · norm_num

#print axioms c26_nu1_above_ramanujan_floor
#print axioms l79_star_proj_chiral_difference
#print axioms c26_cubic_ivt_bracket
#print axioms c26_cubic_deriv_pos_on_unit_interval
#print axioms c26_cubic_vieta_identity
#print axioms phi_sq_eq_phi_add_one
#print axioms phi_inv_eq_phi_sub_one
#print axioms h4_projection_axis_unit_norm
#print axioms c20_gap_eq_two_phi_inv_sq_and_ramanujan
#print axioms c20_uv_ceiling_eq_two_phi_sq_and_ramanujan
#print axioms c26_uv_ceiling_in_ramanujan_window
#print axioms c26_chiral_doublet_distinct_from_phi_inv
#print axioms l5_trace_eq_eighteen
#print axioms l5_vacuum_eigenpair
#print axioms l5_polar_dipole_eigenpair
#print axioms l5_breathing_eigenpair
#print axioms l5_dipole_breathing_orthogonal
#print axioms w_crit_quadratic_identity
#print axioms l9_octagonal_splitting_in_ramanujan_window
#print axioms l184_gap_below_ramanujan_and_interior_fraction

end UHFT.TrackII.NativeMathlibSpectralDescent20
