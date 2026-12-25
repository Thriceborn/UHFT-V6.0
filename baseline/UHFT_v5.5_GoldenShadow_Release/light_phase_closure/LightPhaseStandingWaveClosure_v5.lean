import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# UHFT Light & 3D Phase Closure: Riemann–Silberstein, Standing-Wave Localization & Holoreversal
Completes the formal Lean 4 verification of UHFT's "light in 3D at differing phases" branch:
1. Full complex 3-vector Riemann–Silberstein null condition `F · F = 0 <=> |E|^2 = |B|^2 ∧ E · B = 0`.
2. Complex Poynting extraction `Im(F* × F) = 2 (E × B)` across all 3 spatial components.
3. Exact trigonometric Hopf torus radii relation `R^2 - r^2 = 1` for `R = 1/sin η, r = cos η / sin η`.
4. Counter-propagating light wave localization `Ψ₊ + Ψ₋ = 2 A cos(kx + φ₀) exp(-iωτ)`.
5. Holoreversal conformal inversion `r' = R₀^2 / r` involution and unique neutral boundary `r = R₀`.
6. Golden-ratio Hopf shell angle bounds `η_s = (π/2)(1 - φ^{-s}) ∈ (0, π/2)` for all `s ≥ 1`.
-/

namespace UHFT.LightPhaseStandingWaveClosure

/-- Full complex 3-vector Riemann–Silberstein null condition (`F = E + i B ∈ ℂ³`):
    `Fx^2 + Fy^2 + Fz^2 = 0` holds if and only if `|E|^2 = |B|^2` and `E · B = 0`. -/
theorem riemann_silberstein_complex_null_iff (ex ey ez bx by_ bz : ℝ) :
    let Fx : ℂ := ⟨ex, bx⟩
    let Fy : ℂ := ⟨ey, by_⟩
    let Fz : ℂ := ⟨ez, bz⟩
    Fx ^ 2 + Fy ^ 2 + Fz ^ 2 = 0 ↔
      (ex ^ 2 + ey ^ 2 + ez ^ 2 = bx ^ 2 + by_ ^ 2 + bz ^ 2 ∧
        ex * bx + ey * by_ + ez * bz = 0) := by
  intro Fx Fy Fz
  constructor
  · intro h
    have hre : (Fx ^ 2 + Fy ^ 2 + Fz ^ 2).re = 0 := by rw [h]; rfl
    have him : (Fx ^ 2 + Fy ^ 2 + Fz ^ 2).im = 0 := by rw [h]; rfl
    simp only [Fx, Fy, Fz, sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at hre him
    constructor <;> linarith
  · rintro ⟨h_eq, h_orth⟩
    apply Complex.ext
    · simp only [Fx, Fy, Fz, sq, Complex.add_re, Complex.mul_re, Complex.zero_re]
      linarith
    · simp only [Fx, Fy, Fz, sq, Complex.add_im, Complex.mul_im, Complex.zero_im]
      linarith

/-- Complex Poynting extraction: for `F = E + i B ∈ ℂ³`, the imaginary part of `F* × F`
    recovers `2 (E × B)` identically across all three spatial components. -/
theorem riemann_silberstein_poynting_cross_im (ex ey ez bx by_ bz : ℝ) :
    let Fx : ℂ := ⟨ex, bx⟩
    let Fy : ℂ := ⟨ey, by_⟩
    let Fz : ℂ := ⟨ez, bz⟩
    ((starRingEnd ℂ Fy * Fz - starRingEnd ℂ Fz * Fy).im = 2 * (ey * bz - ez * by_)) ∧
      ((starRingEnd ℂ Fz * Fx - starRingEnd ℂ Fx * Fz).im = 2 * (ez * bx - ex * bz)) ∧
      ((starRingEnd ℂ Fx * Fy - starRingEnd ℂ Fy * Fx).im = 2 * (ex * by_ - ey * bx)) := by
  intro Fx Fy Fz
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Fx, Fy, Fz, Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

/-- Exact trigonometric Hopf torus radii relation: for any fiber angle `η` with `sin η ≠ 0`,
    major radius `R = 1 / sin η` and minor radius `r = cos η / sin η` satisfy `R^2 - r^2 = 1`. -/
theorem hopf_torus_radii_trig_identity (η : ℝ) (hsin : Real.sin η ≠ 0) :
    (1 / Real.sin η) ^ 2 - (Real.cos η / Real.sin η) ^ 2 = 1 := by
  have h1 : Real.sin η ^ 2 + Real.cos η ^ 2 = 1 := Real.sin_sq_add_cos_sq η
  field_simp [hsin]
  linarith

/-- Counter-propagating light wave localization: two opposing traveling waves `Ψ₊` and `Ψ₋`
    interfere to form a stationary spatial envelope `2 A cos(k x + φ₀)` modulated by `exp(-i ω τ)`. -/
theorem standing_wave_counter_propagating_localization (A k x ω τ φ₀ : ℝ) :
    (A : ℂ) * Complex.exp (Complex.I * ((k * x - ω * τ + φ₀ : ℝ) : ℂ)) +
      (A : ℂ) * Complex.exp (-Complex.I * ((k * x + ω * τ + φ₀ : ℝ) : ℂ)) =
    (2 * (A : ℂ) * (Real.cos (k * x + φ₀) : ℂ)) * Complex.exp (-Complex.I * ((ω * τ : ℝ) : ℂ)) := by
  have h1 : Complex.I * ((k * x - ω * τ + φ₀ : ℝ) : ℂ) =
      Complex.I * ((k * x + φ₀ : ℝ) : ℂ) + (-Complex.I * ((ω * τ : ℝ) : ℂ)) := by
    push_cast
    ring
  have h2 : -Complex.I * ((k * x + ω * τ + φ₀ : ℝ) : ℂ) =
      -Complex.I * ((k * x + φ₀ : ℝ) : ℂ) + (-Complex.I * ((ω * τ : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add]
  have hcos' : Complex.exp (Complex.I * ((k * x + φ₀ : ℝ) : ℂ)) +
      Complex.exp (-Complex.I * ((k * x + φ₀ : ℝ) : ℂ)) =
      2 * (Real.cos (k * x + φ₀) : ℂ) := by
    have ha : Complex.I * ((k * x + φ₀ : ℝ) : ℂ) = ((k * x + φ₀ : ℝ) : ℂ) * Complex.I := by ring
    have hb : -Complex.I * ((k * x + φ₀ : ℝ) : ℂ) = (-((k * x + φ₀ : ℝ) : ℂ)) * Complex.I := by ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos]
    ring
  calc
    (A : ℂ) * (Complex.exp (Complex.I * ((k * x + φ₀ : ℝ) : ℂ)) * Complex.exp (-Complex.I * ((ω * τ : ℝ) : ℂ))) +
        (A : ℂ) * (Complex.exp (-Complex.I * ((k * x + φ₀ : ℝ) : ℂ)) * Complex.exp (-Complex.I * ((ω * τ : ℝ) : ℂ)))
      = (A : ℂ) * (Complex.exp (Complex.I * ((k * x + φ₀ : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((k * x + φ₀ : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * ((ω * τ : ℝ) : ℂ)) := by ring
    _ = (2 * (A : ℂ) * (Real.cos (k * x + φ₀) : ℂ)) * Complex.exp (-Complex.I * ((ω * τ : ℝ) : ℂ)) := by
        rw [hcos']
        ring

/-- Holoreversal conformal inversion `r' = R₀^2 / r` is an exact involution and has a unique
    neutral fixed-point boundary ("place of joining") at `r = R₀` for `r, R₀ > 0`. -/
theorem holoreversal_conformal_inversion_involution_and_boundary (R₀ r : ℝ)
    (hR₀ : 0 < R₀) (hr : 0 < r) :
    R₀ ^ 2 / (R₀ ^ 2 / r) = r ∧ (R₀ ^ 2 / r = r ↔ r = R₀) := by
  have hR₀_ne : R₀ ≠ 0 := hR₀.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  refine ⟨?_, ?_⟩
  · field_simp [hR₀_ne, hr_ne]
  · constructor
    · intro h
      have hsq : r ^ 2 = R₀ ^ 2 := by
        calc r ^ 2 = r * r := sq r
        _ = r * (R₀ ^ 2 / r) := by rw [h]
        _ = R₀ ^ 2 := by field_simp [hr_ne]
      nlinarith
    · intro h
      rw [h]
      field_simp [hR₀_ne]

/-- Golden-ratio Hopf shell angle `η_s = (π/2)(1 - φ^{-s})` lies strictly inside `(0, π/2)`
    for every shell index `s ≥ 1`, guaranteeing non-degenerate nested toroidal shells. -/
theorem golden_hopf_shell_angle_bounds (s : ℕ) (hs : 1 ≤ s) :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let η : ℝ := (Real.pi / 2) * (1 - φ ^ (-(s : ℤ)))
    0 < η ∧ η < Real.pi / 2 := by
  intro φ η
  have h5 : 1 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hφ_gt_one : 1 < φ := by
    dsimp only [φ]
    linarith
  have hφ_pos : 0 < φ := by linarith
  have hpow_pos : 0 < φ ^ (-(s : ℤ)) := zpow_pos hφ_pos _
  have hs_pos : (0 : ℤ) < (s : ℤ) := by omega
  have hpow_lt_one : φ ^ (-(s : ℤ)) < 1 := by
    rw [zpow_neg, inv_lt_one_iff₀]
    right
    exact one_lt_zpow₀ hφ_gt_one hs_pos
  have hpi : 0 < Real.pi / 2 := div_pos Real.pi_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · dsimp only [η]
    exact mul_pos hpi (sub_pos.mpr hpow_lt_one)
  · dsimp only [η]
    calc (Real.pi / 2) * (1 - φ ^ (-(s : ℤ)))
        < (Real.pi / 2) * 1 := mul_lt_mul_of_pos_left (sub_lt_self 1 hpow_pos) hpi
      _ = Real.pi / 2 := mul_one _

#print axioms riemann_silberstein_complex_null_iff
#print axioms riemann_silberstein_poynting_cross_im
#print axioms hopf_torus_radii_trig_identity
#print axioms standing_wave_counter_propagating_localization
#print axioms holoreversal_conformal_inversion_involution_and_boundary
#print axioms golden_hopf_shell_angle_bounds

end UHFT.LightPhaseStandingWaveClosure
