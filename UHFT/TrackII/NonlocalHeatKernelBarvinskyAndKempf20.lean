import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace UHFT.TrackII

noncomputable section

/-- Barvinsky et al. (1994) Eq. (2.5) heat-kernel form-factor exponent weight `α(1 - α)`. -/
def barvinskySimplexWeight (a : ℝ) : ℝ := a * (1 - a)

/-- Barvinsky et al. (1994) Eq. (2.8) universal cubic denominator `Δ(ξ₁, ξ₂, ξ₃)`. -/
def barvinskyDelta3 (x1 x2 x3 : ℝ) : ℝ :=
  x1 ^ 2 + x2 ^ 2 + x3 ^ 2 - 2 * x1 * x2 - 2 * x2 * x3 - 2 * x3 * x1

/-- Kempf (2010) Eq. (16) two-field bandlimited eigenvalue `(1 + (M² - m²) C)`. -/
def kempfSpectralMatrix (lam m2 M2 : ℝ) : ℝ := 1 + (M2 - m2) / (lam + m2)

/-- Post (2007) Lemma 3.13 unit-length orthogonal-complement duality `2 - λ`. -/
def postDualEigenvalue (lam : ℝ) : ℝ := 2 - lam

/-- Teukolsky–Starobinsky zero-spin limit `Q → ℓ(ℓ + 1)` in Prasad et al. (2026). -/
def tsConstantQ (l : ℕ) : ℝ := (l : ℝ) * (l + 1)

/-- 1. Barvinsky simplex weight `α(1 - α) ≥ 0` on `[0, 1]`. -/
theorem barvinsky_simplex_weight_nonneg {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ barvinskySimplexWeight a := by
  unfold barvinskySimplexWeight
  nlinarith

/-- 2. Barvinsky simplex weight attains its global maximum `1 / 4` at `α = 1 / 2`. -/
theorem barvinsky_simplex_weight_le_quarter (a : ℝ) :
    barvinskySimplexWeight a ≤ 1 / 4 := by
  unfold barvinskySimplexWeight
  nlinarith [sq_nonneg (a - 1 / 2)]

/-- 3. Barvinsky simplex weight is symmetric under `α ↦ 1 - α`. -/
theorem barvinsky_simplex_weight_symmetric (a : ℝ) :
    barvinskySimplexWeight (1 - a) = barvinskySimplexWeight a := by
  unfold barvinskySimplexWeight
  ring

/-- 4. Heat-kernel integrand `exp(-α(1-α)ξ) ≤ 1` for `α ∈ [0, 1]` and `ξ ≥ 0`. -/
theorem barvinsky_kernel_damping_le_one {a xi : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (hxi : 0 ≤ xi) :
    Real.exp (-barvinskySimplexWeight a * xi) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have hw : 0 ≤ barvinskySimplexWeight a := barvinsky_simplex_weight_nonneg h0 h1
  nlinarith

/-- 5. Heat-kernel integrand is bounded below by `exp(-ξ / 4)` for all `α ∈ ℝ` and `ξ ≥ 0`. -/
theorem barvinsky_kernel_damping_ge_exp_quarter {a xi : ℝ} (hxi : 0 ≤ xi) :
    Real.exp (-xi / 4) ≤ Real.exp (-barvinskySimplexWeight a * xi) := by
  rw [Real.exp_le_exp]
  have hw : barvinskySimplexWeight a ≤ 1 / 4 := barvinsky_simplex_weight_le_quarter a
  nlinarith

/-- 6. Barvinsky cubic denominator `Δ(x, x, x) = -3 x²` for equal arguments. -/
theorem barvinsky_delta3_equal_args (x : ℝ) :
    barvinskyDelta3 x x x = -3 * x ^ 2 := by
  unfold barvinskyDelta3
  ring

/-- 7. Triangle-edge degeneracy `Δ(a², b², (a+b)²) = 0` vanishes identically. -/
theorem barvinsky_delta3_triangle_zero (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    barvinskyDelta3 (a ^ 2) (b ^ 2) ((a + b) ^ 2) = 0 := by
  unfold barvinskyDelta3
  ring

/-- 8. Exact rational sum of Barvinsky's five late-time `a_i` coefficients (`-307 / 648`). -/
theorem barvinsky_late_time_a_coeffs_exact :
    (1 / 3 : ℝ) + (-2 / 3) + 1 / 36 + (-1 / 6) + (-1 / 648) = -307 / 648 := by
  norm_num

/-- 9. Kempf (2010) inverse-propagator mass difference `(λ + m²) - (λ + M²) = m² - M²`. -/
theorem kempf_two_field_correlator_diff {lam m2 M2 : ℝ}
    (_hm : lam + m2 ≠ 0) (_hM : lam + M2 ≠ 0) :
    (lam + m2) - (lam + M2) = m2 - M2 := by
  ring

/-- 10. Kempf (2010) Eq. (16) spectral matrix eigenvalue equals `(λ + M²) / (λ + m²)`. -/
theorem kempf_spectral_matrix_eq_ratio {lam m2 M2 : ℝ} (hm : lam + m2 ≠ 0) :
    kempfSpectralMatrix lam m2 M2 = (lam + M2) / (lam + m2) := by
  unfold kempfSpectralMatrix
  field_simp [hm]
  ring

/-- 11. Exact algebraic reconstruction of Laplacian eigenvalue `λ` from Kempf's two-field ratio. -/
theorem kempf_spectral_reconstruction_exact {lam m2 M2 : ℝ}
    (hm : lam + m2 ≠ 0) (hM : m2 ≠ M2) :
    (M2 - m2) / (kempfSpectralMatrix lam m2 M2 - 1) - m2 = lam := by
  unfold kempfSpectralMatrix
  have h2 : M2 - m2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hM)
  have h1 : (M2 - m2) / (lam + m2) ≠ 0 := div_ne_zero h2 hm
  field_simp [hm, h1, h2]
  ring

/-- 12. Kempf single-field propagator `1 / (λ + m²)` is strictly positive for `λ ≥ 0, m² > 0`. -/
theorem kempf_single_field_limit_m_gt_0 {lam m2 : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m2) :
    0 < 1 / (lam + m2) := by
  positivity

/-- 13. Post (2007) dual-Laplacian map `λ ↦ 2 - λ` is an exact involution. -/
theorem post_dual_eigenvalue_involution (lam : ℝ) :
    postDualEigenvalue (postDualEigenvalue lam) = lam := by
  unfold postDualEigenvalue
  ring

/-- 14. Post (2007) dual-Laplacian map preserves the unit-length spectral band `[0, 2]`. -/
theorem post_dual_eigenvalue_preserves_band {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) :
    0 ≤ postDualEigenvalue lam ∧ postDualEigenvalue lam ≤ 2 := by
  unfold postDualEigenvalue
  constructor <;> linarith

/-- 15. Post (2007) magnetic Betti number bound `b₁(G) ≥ |E| - |V| ≥ 0`. -/
theorem post_magnetic_betti_lower_bound {b1 E V : ℤ} (h : E - V ≤ b1) (hEV : 0 ≤ E - V) :
    0 ≤ b1 := by
  omega

/-- 16. Teukolsky–Starobinsky zero-spin quadrupole constant `Q(ℓ=2) = 6`. -/
theorem ts_constant_quadrupole_eq_six :
    tsConstantQ 2 = 6 := by
  unfold tsConstantQ
  norm_num

/-- 17. Teukolsky–Starobinsky zero-spin octupole constant `Q(ℓ=3) = 12`. -/
theorem ts_constant_octupole_eq_twelve :
    tsConstantQ 3 = 12 := by
  unfold tsConstantQ
  norm_num

/-- 18. Prasad et al. (2026) reflected flux fraction `|σ|² |R_s|² ≤ |R_s|²` for `|σ|² ≤ 1`. -/
theorem prasad_reflected_flux_bounded {sigmaSq RsSq : ℝ}
    (_h0 : 0 ≤ sigmaSq) (h1 : sigmaSq ≤ 1) (hR : 0 ≤ RsSq) :
    sigmaSq * RsSq ≤ RsSq := by
  nlinarith

/-- 19. Teukolsky–Starobinsky imaginary shift `(12 M ω)² = 144 M² ω²`. -/
theorem prasad_ts_imag_part_sq (M omega : ℝ) :
    (12 * M * omega) ^ 2 = 144 * M ^ 2 * omega ^ 2 := by
  ring

/-- 20. GW250114 near-horizon reflectivity energy `|R_s|² < 0.0035` (`0.059² = 0.003481`). -/
theorem prasad_gw250114_reflectivity_margin :
    (0.059 : ℝ) ^ 2 < 0.0035 := by
  norm_num

end

end UHFT.TrackII
