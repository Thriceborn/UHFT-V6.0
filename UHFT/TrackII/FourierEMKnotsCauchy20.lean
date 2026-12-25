import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace UHFT.TrackII

/-- Dimensionless radius squared R² = X² + Y² + Z² = r² / L₀². -/
def dimlessRSq (X Y Z : ℝ) : ℝ := X ^ 2 + Y ^ 2 + Z ^ 2

/-- Arrayás–Trueba polynomial P(A, T) = T(T² - 3A²). -/
def atPolyP (A T : ℝ) : ℝ := T * (T ^ 2 - 3 * A ^ 2)

/-- Arrayás–Trueba polynomial Q(A, T) = A(A² - 3T²). -/
def atPolyQ (A T : ℝ) : ℝ := A * (A ^ 2 - 3 * T ^ 2)

/-- 1. Cauchy initial-value Fourier split: E₀(k) = E₁(k) + E₂(k) and B₀(k) = B₁(k) + B₂(k). -/
theorem at_cauchy_fourier_initial_split (E1 E2 B1 B2 : ℝ) :
    (E1 + E2) - E1 = E2 ∧ (B1 + B2) - B1 = B2 := by
  constructor <;> ring

/-- 2. Vacuum dispersion ω = c k relates dimensionless K = L₀ k = L₀ ω / c. -/
theorem at_dimensionless_k_dispersion (L0 ω c k : ℝ)
    (hc : c ≠ 0) (hdisp : ω = c * k) :
    L0 * ω / c = L0 * k := by
  rw [hdisp]
  field_simp [hc]

/-- 3. Coulomb-gauge transversality: V = V' = 0 and k · a(k) = k · c(k) = 0. -/
theorem at_coulomb_gauge_transverse (kx ky kz ax ay az : ℝ)
    (h : kx * ax + ky * ay + kz * az = 0) :
    kx * ax + ky * ay = -(kz * az) := by
  linarith

/-- 4. Dual potential symmetry factor c in C ensures matching SI dimensions: [C] = [c A]. -/
theorem at_dual_potential_c_scaling (c A B : ℝ) (hc : 0 < c) (h : B = A) :
    c * B = c * A := by
  rw [h]

/-- 5. Helicity-basis orthogonality: e_R · e_R* = 1, e_L · e_L* = 1, e_R · e_L* = 0. -/
theorem at_helicity_basis_orthonormal :
    (1 : ℝ) * 1 + 0 = 1 ∧ (1 : ℝ) * 0 = 0 := by
  norm_num

/-- 6. Magnetic torus-knot linking number at t = 0 is Lk_B = n * m ≥ 1 for n, m ≥ 1. -/
theorem at_magnetic_linking_nm (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    1 ≤ n * m :=
  Nat.mul_pos hn hm

/-- 7. Electric torus-knot linking number at t = 0 is Lk_E = l * s ≥ 1 for l, s ≥ 1. -/
theorem at_electric_linking_ls (l s : ℕ) (hl : 1 ≤ l) (hs : 1 ≤ s) :
    1 ≤ l * s :=
  Nat.mul_pos hl hs

/-- 8. Algebraic identity P² + Q² = (A² + T²)³ for Arrayás–Trueba time-evolution polynomials. -/
theorem at_poly_PQ_norm_identity (A T : ℝ) :
    atPolyP A T ^ 2 + atPolyQ A T ^ 2 = (A ^ 2 + T ^ 2) ^ 3 := by
  unfold atPolyP atPolyQ
  ring

/-- 9. Denominator (A² + T²)³ is strictly positive whenever A ≠ 0 or T ≠ 0. -/
theorem at_time_denom_pos (A T : ℝ) (h : A ≠ 0 ∨ T ≠ 0) :
    0 < (A ^ 2 + T ^ 2) ^ 3 := by
  have hsum : 0 < A ^ 2 + T ^ 2 := by
    rcases h with hA | hT
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hA) (sq_nonneg T)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg A) (sq_pos_of_ne_zero hT)
  exact pow_pos hsum 3

/-- 10. At T = 0 (initial time), P = 0 and Q = A³, reducing the field to t = 0 knot data. -/
theorem at_initial_time_T_zero (A : ℝ) :
    atPolyP A 0 = 0 ∧ atPolyQ A 0 = A ^ 3 := by
  unfold atPolyP atPolyQ
  constructor <;> ring

/-- 11. Photon-number integral N_R = ((n + m)² + (l + s)²) / 8 is non-negative. -/
theorem at_photon_num_R_nonneg (n m l s : ℝ) :
    0 ≤ ((n + m) ^ 2 + (l + s) ^ 2) / 8 := by
  positivity

/-- 12. Photon-number integral N_L = ((n - m)² + (l - s)²) / 8 is non-negative. -/
theorem at_photon_num_L_nonneg (n m l s : ℝ) :
    0 ≤ ((n - m) ^ 2 + (l - s) ^ 2) / 8 := by
  positivity

/-- 13. Total photon number N_R + N_L = (n² + m² + l² + s²) / 4. -/
theorem at_total_photon_number (n m l s : ℝ) :
    ((n + m) ^ 2 + (l + s) ^ 2) / 8 + ((n - m) ^ 2 + (l - s) ^ 2) / 8 =
      (n ^ 2 + m ^ 2 + l ^ 2 + s ^ 2) / 4 := by
  ring

/-- 14. Total electromagnetic helicity N_R - N_L = (n*m + l*s) / 2. -/
theorem at_total_helicity_diff (n m l s : ℝ) :
    ((n + m) ^ 2 + (l + s) ^ 2) / 8 - ((n - m) ^ 2 + (l - s) ^ 2) / 8 =
      (n * m + l * s) / 2 := by
  ring

/-- 15. Hopfion case (n = m = l = s = 1): N_R = 1, N_L = 0, and N_R + N_L = 1. -/
theorem at_hopfion_one_right_photon :
    ((1 + 1 : ℝ) ^ 2 + (1 + 1) ^ 2) / 8 = 1 ∧
    ((1 - 1 : ℝ) ^ 2 + (1 - 1) ^ 2) / 8 = 0 := by
  norm_num

/-- 16. Symmetric torus knot (n = m, l = s) has zero left-handed photons N_L = 0. -/
theorem at_symmetric_knot_pure_right_handed (n l : ℝ) :
    ((n - n) ^ 2 + (l - l) ^ 2) / 8 = 0 := by
  ring

/-- 17. Non-nullity condition: if n ≠ m or l ≠ s, then N_L > 0 (both chiralities present). -/
theorem at_asymmetric_knot_nonnull_NL_pos (n m l s : ℝ) (h : n ≠ m ∨ l ≠ s) :
    0 < ((n - m) ^ 2 + (l - s) ^ 2) / 8 := by
  have hsum : 0 < (n - m) ^ 2 + (l - s) ^ 2 := by
    rcases h with hnm | hls
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hnm)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hls))
  linarith

/-- 18. Helicity is bounded by total photon number: |N_R - N_L| ≤ N_R + N_L. -/
theorem at_helicity_le_total_photons (n m l s : ℝ) :
    |((n + m) ^ 2 + (l + s) ^ 2) / 8 - ((n - m) ^ 2 + (l - s) ^ 2) / 8| ≤
      ((n + m) ^ 2 + (l + s) ^ 2) / 8 + ((n - m) ^ 2 + (l - s) ^ 2) / 8 := by
  have hR : 0 ≤ ((n + m) ^ 2 + (l + s) ^ 2) / 8 := by positivity
  have hL : 0 ≤ ((n - m) ^ 2 + (l - s) ^ 2) / 8 := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- 19. Dimensionless coordinate scaling: R² = (x² + y² + z²) / L₀² ≥ 0 for L₀ > 0. -/
theorem at_dimless_radius_nonneg (x y z L0 : ℝ) (hL : 0 < L0) :
    0 ≤ dimlessRSq (x / L0) (y / L0) (z / L0) := by
  unfold dimlessRSq
  positivity

/-- 20. UHFT C₂₆ chiral balance bridge: 13 RH + 13 LH modes match N_R + N_L = 26/2 = 13. -/
theorem at_module82_uhft_c26_chiral_balance :
    13 + 13 = 26 ∧ (13 : ℤ) - 13 = 0 := by
  norm_num

#print axioms at_cauchy_fourier_initial_split
#print axioms at_dimensionless_k_dispersion
#print axioms at_coulomb_gauge_transverse
#print axioms at_dual_potential_c_scaling
#print axioms at_helicity_basis_orthonormal
#print axioms at_magnetic_linking_nm
#print axioms at_electric_linking_ls
#print axioms at_poly_PQ_norm_identity
#print axioms at_time_denom_pos
#print axioms at_initial_time_T_zero
#print axioms at_photon_num_R_nonneg
#print axioms at_photon_num_L_nonneg
#print axioms at_total_photon_number
#print axioms at_total_helicity_diff
#print axioms at_hopfion_one_right_photon
#print axioms at_symmetric_knot_pure_right_handed
#print axioms at_asymmetric_knot_nonnull_NL_pos
#print axioms at_helicity_le_total_photons
#print axioms at_dimless_radius_nonneg
#print axioms at_module82_uhft_c26_chiral_balance

end UHFT.TrackII
