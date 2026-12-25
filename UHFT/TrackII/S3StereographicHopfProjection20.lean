import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

namespace UHFT.TrackII.S3StereographicHopfProjection20

/-- Unit 3-sphere S³ predicate in ℂ². -/
def isOnS3 (z₁ z₂ : ℂ) : Prop :=
  Complex.normSq z₁ + Complex.normSq z₂ = 1

/-- Classical Hopf map S³ ⊂ ℂ² → S² ⊂ ℝ³. -/
noncomputable def hopfMap (z₁ z₂ : ℂ) : Fin 3 → ℝ :=
  ![2 * (z₁ * star z₂).re, 2 * (z₁ * star z₂).im, Complex.normSq z₁ - Complex.normSq z₂]

/-- Squared Euclidean norm r² = x₀² + x₁² + x₂² in ℝ³. -/
noncomputable def normSqR3 (x : Fin 3 → ℝ) : ℝ :=
  dotProduct x x

/-- Forward stereographic projection σ : S³ \ {(1, 0)} → ℝ³ from North Pole N = (1, 0). -/
noncomputable def stereoProjS3 (z₁ z₂ : ℂ) : Fin 3 → ℝ :=
  let d : ℝ := 1 - z₁.re
  ![z₁.im / d, z₂.re / d, z₂.im / d]

/-- Inverse stereographic projection σ⁻¹ : ℝ³ → S³ \ {(1, 0)} (first ℂ component). -/
noncomputable def stereoInvZ1 (x : Fin 3 → ℝ) : ℂ :=
  let r2 : ℝ := normSqR3 x
  (((r2 - 1) / (r2 + 1) : ℝ) : ℂ) + Complex.I * (((2 * x 0) / (r2 + 1) : ℝ) : ℂ)

/-- Inverse stereographic projection σ⁻¹ : ℝ³ → S³ \ {(1, 0)} (second ℂ component). -/
noncomputable def stereoInvZ2 (x : Fin 3 → ℝ) : ℂ :=
  let r2 : ℝ := normSqR3 x
  (((2 * x 1) / (r2 + 1) : ℝ) : ℂ) + Complex.I * (((2 * x 2) / (r2 + 1) : ℝ) : ℂ)

/-- Composed Rañada/Hopfion field H ∘ σ⁻¹ : ℝ³ → S² ⊂ ℝ³. -/
noncomputable def hopfR3 (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  hopfMap (stereoInvZ1 x) (stereoInvZ2 x)

/-- Conformal inversion I(x) = x / |x|² on ℝ³ \ {0}. -/
noncomputable def conformalInversionR3 (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let r2 : ℝ := normSqR3 x
  ![x 0 / r2, x 1 / r2, x 2 / r2]

/-- Squared chordal distance |u - v|² in ℂ² ≅ ℝ⁴. -/
noncomputable def chordalDistSqC2 (u₁ u₂ v₁ v₂ : ℂ) : ℝ :=
  Complex.normSq (u₁ - v₁) + Complex.normSq (u₂ - v₂)

private lemma stereoInvZ1_re (x : Fin 3 → ℝ) :
    (stereoInvZ1 x).re = (normSqR3 x - 1) / (normSqR3 x + 1) := by
  unfold stereoInvZ1
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero]

private lemma stereoInvZ1_im (x : Fin 3 → ℝ) :
    (stereoInvZ1 x).im = 2 * x 0 / (normSqR3 x + 1) := by
  unfold stereoInvZ1
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul, zero_add]

private lemma stereoInvZ2_re (x : Fin 3 → ℝ) :
    (stereoInvZ2 x).re = 2 * x 1 / (normSqR3 x + 1) := by
  unfold stereoInvZ2
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero]

private lemma stereoInvZ2_im (x : Fin 3 → ℝ) :
    (stereoInvZ2 x).im = 2 * x 2 / (normSqR3 x + 1) := by
  unfold stereoInvZ2
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul, zero_add]

/-- Theorem 258.1: Denominator 1 + |x|² is strictly positive for all x ∈ ℝ³. -/
theorem stereoInv_denom_pos (x : Fin 3 → ℝ) : 0 < normSqR3 x + 1 := by
  simp only [normSqR3, dotProduct, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]

/-- Theorem 258.2: Inverse stereographic projection lands exactly on S³ (|z₁|² + |z₂|² = 1). -/
theorem stereoInv_on_S3 (x : Fin 3 → ℝ) :
    isOnS3 (stereoInvZ1 x) (stereoInvZ2 x) := by
  have hden : normSqR3 x + 1 ≠ 0 := (stereoInv_denom_pos x).ne'
  have hr : normSqR3 x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
    simp [normSqR3, dotProduct, Fin.sum_univ_three]
  simp only [isOnS3, Complex.normSq_apply, stereoInvZ1_re, stereoInvZ1_im,
    stereoInvZ2_re, stereoInvZ2_im]
  field_simp [hden]
  nlinarith [hr]

/-- Theorem 258.3: Image of σ⁻¹ never hits the North Pole (1 - Re(z₁) = 2 / (|x|² + 1) > 0). -/
theorem stereoInv_avoids_north_pole (x : Fin 3 → ℝ) :
    1 - (stereoInvZ1 x).re = 2 / (normSqR3 x + 1) ∧ 0 < 1 - (stereoInvZ1 x).re := by
  have hpos : 0 < normSqR3 x + 1 := stereoInv_denom_pos x
  have hden : normSqR3 x + 1 ≠ 0 := hpos.ne'
  have hre : (stereoInvZ1 x).re = (normSqR3 x - 1) / (normSqR3 x + 1) := stereoInvZ1_re x
  have h2 : 1 - (stereoInvZ1 x).re = 2 / (normSqR3 x + 1) := by
    rw [hre]
    field_simp [hden]
    ring
  refine ⟨h2, ?_⟩
  rw [h2]
  positivity

/-- Theorem 258.4: Image of σ⁻¹ is never equal to (1, 0) ∈ S³. -/
theorem stereoInv_ne_north_pole (x : Fin 3 → ℝ) :
    stereoInvZ1 x ≠ 1 := by
  intro h1
  have hpos := (stereoInv_avoids_north_pole x).2
  rw [h1] at hpos
  simp at hpos

/-- Theorem 258.5: Left inverse σ(σ⁻¹(x)) = x for all x ∈ ℝ³. -/
theorem stereoProj_left_inv (x : Fin 3 → ℝ) :
    stereoProjS3 (stereoInvZ1 x) (stereoInvZ2 x) = x := by
  have hden : normSqR3 x + 1 ≠ 0 := (stereoInv_denom_pos x).ne'
  have hd : 1 - (stereoInvZ1 x).re = 2 / (normSqR3 x + 1) :=
    (stereoInv_avoids_north_pole x).1
  ext i
  fin_cases i <;> simp [stereoProjS3, hd, stereoInvZ1_im, stereoInvZ2_re, stereoInvZ2_im] <;>
    field_simp [hden]

/-- Theorem 258.6: On S³ \ {(1, 0)}, the projection denominator 1 - Re(z₁) is strictly positive. -/
theorem s3_north_pole_gap_pos (z₁ z₂ : ℂ) (hs : isOnS3 z₁ z₂) (hn : z₁ ≠ 1) :
    0 < 1 - z₁.re := by
  have hsq : z₁.re * z₁.re + z₁.im * z₁.im + (z₂.re * z₂.re + z₂.im * z₂.im) = 1 := by
    simpa [isOnS3, Complex.normSq_apply] using hs
  have hle : z₁.re ≤ 1 := by
    nlinarith [sq_nonneg (z₁.re - 1), mul_self_nonneg z₁.im,
      mul_self_nonneg z₂.re, mul_self_nonneg z₂.im]
  have hne : z₁.re ≠ 1 := by
    intro hre
    have him : z₁.im = 0 := by nlinarith
    apply hn
    exact Complex.ext hre him
  linarith

/-- Theorem 258.7: Radial identity |σ(z₁, z₂)|² + 1 = 2 / (1 - Re(z₁)) on S³ \ {(1, 0)}. -/
theorem stereoProj_norm_sq_add_one (z₁ z₂ : ℂ) (hs : isOnS3 z₁ z₂) (hn : z₁ ≠ 1) :
    normSqR3 (stereoProjS3 z₁ z₂) + 1 = 2 / (1 - z₁.re) := by
  have hd : 0 < 1 - z₁.re := s3_north_pole_gap_pos z₁ z₂ hs hn
  have hsq : z₁.re * z₁.re + z₁.im * z₁.im + (z₂.re * z₂.re + z₂.im * z₂.im) = 1 := by
    simpa [isOnS3, Complex.normSq_apply] using hs
  simp [normSqR3, stereoProjS3, dotProduct, Fin.sum_univ_three]
  field_simp [hd.ne']
  nlinarith [hsq]

/-- Theorem 258.8: Right inverse (z₁ component): σ⁻¹(σ(z₁, z₂))₁ = z₁ on S³ \ {(1, 0)}. -/
theorem stereoInv_right_inv_z1 (z₁ z₂ : ℂ) (hs : isOnS3 z₁ z₂) (hn : z₁ ≠ 1) :
    stereoInvZ1 (stereoProjS3 z₁ z₂) = z₁ := by
  have hd : 0 < 1 - z₁.re := s3_north_pole_gap_pos z₁ z₂ hs hn
  have hr2 : normSqR3 (stereoProjS3 z₁ z₂) + 1 = 2 / (1 - z₁.re) :=
    stereoProj_norm_sq_add_one z₁ z₂ hs hn
  apply Complex.ext
  · rw [stereoInvZ1_re,
      show normSqR3 (stereoProjS3 z₁ z₂) - 1 = (normSqR3 (stereoProjS3 z₁ z₂) + 1) - 2 by ring,
      hr2]
    field_simp [hd.ne']
    ring
  · rw [stereoInvZ1_im]
    have hx0 : stereoProjS3 z₁ z₂ 0 = z₁.im / (1 - z₁.re) := by simp [stereoProjS3]
    rw [hx0, hr2]
    field_simp [hd.ne']

/-- Theorem 258.9: Right inverse (z₂ component): σ⁻¹(σ(z₁, z₂))₂ = z₂ on S³ \ {(1, 0)}. -/
theorem stereoInv_right_inv_z2 (z₁ z₂ : ℂ) (hs : isOnS3 z₁ z₂) (hn : z₁ ≠ 1) :
    stereoInvZ2 (stereoProjS3 z₁ z₂) = z₂ := by
  have hd : 0 < 1 - z₁.re := s3_north_pole_gap_pos z₁ z₂ hs hn
  have hr2 : normSqR3 (stereoProjS3 z₁ z₂) + 1 = 2 / (1 - z₁.re) :=
    stereoProj_norm_sq_add_one z₁ z₂ hs hn
  apply Complex.ext
  · rw [stereoInvZ2_re]
    have hx1 : stereoProjS3 z₁ z₂ 1 = z₂.re / (1 - z₁.re) := by simp [stereoProjS3]
    rw [hx1, hr2]
    field_simp [hd.ne']
  · rw [stereoInvZ2_im]
    have hx2 : stereoProjS3 z₁ z₂ 2 = z₂.im / (1 - z₁.re) := by simp [stereoProjS3]
    rw [hx2, hr2]
    field_simp [hd.ne']

/-- Theorem 258.10: Exact chordal-distance conformal pullback |σ⁻¹(x) - σ⁻¹(y)|² = 4|x - y|² / ((1+|x|²)(1+|y|²)). -/
theorem stereoInv_chordal_distance_identity (x y : Fin 3 → ℝ) :
    chordalDistSqC2 (stereoInvZ1 x) (stereoInvZ2 x) (stereoInvZ1 y) (stereoInvZ2 y) =
      4 * normSqR3 (x - y) / ((normSqR3 x + 1) * (normSqR3 y + 1)) := by
  have hx : normSqR3 x + 1 ≠ 0 := (stereoInv_denom_pos x).ne'
  have hy : normSqR3 y + 1 ≠ 0 := (stereoInv_denom_pos y).ne'
  have hrx : normSqR3 x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
    simp [normSqR3, dotProduct, Fin.sum_univ_three]
  have hry : normSqR3 y = y 0 * y 0 + y 1 * y 1 + y 2 * y 2 := by
    simp [normSqR3, dotProduct, Fin.sum_univ_three]
  have hrxy : normSqR3 (x - y) =
      (x 0 - y 0) * (x 0 - y 0) + (x 1 - y 1) * (x 1 - y 1) + (x 2 - y 2) * (x 2 - y 2) := by
    simp [normSqR3, dotProduct, Fin.sum_univ_three]
  simp only [chordalDistSqC2, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    stereoInvZ1_re, stereoInvZ1_im, stereoInvZ2_re, stereoInvZ2_im]
  rw [hrx, hry, hrxy]
  field_simp [hx, hy]
  ring

/-- Theorem 258.11: Composed Hopf map H ∘ σ⁻¹ sends all of ℝ³ into the unit 2-sphere S². -/
theorem hopfR3_on_S2 (x : Fin 3 → ℝ) :
    dotProduct (hopfR3 x) (hopfR3 x) = 1 := by
  have hs : isOnS3 (stereoInvZ1 x) (stereoInvZ2 x) := stereoInv_on_S3 x
  have hid : dotProduct (hopfMap (stereoInvZ1 x) (stereoInvZ2 x))
      (hopfMap (stereoInvZ1 x) (stereoInvZ2 x)) =
      (Complex.normSq (stereoInvZ1 x) + Complex.normSq (stereoInvZ2 x)) ^ 2 := by
    simp [hopfMap, dotProduct, Fin.sum_univ_three, Complex.normSq_apply]
    ring
  simp only [hopfR3]
  rw [hid, hs, one_pow]

/-- Theorem 258.12: Origin x = 0 ∈ ℝ³ lifts to (-1, 0) ∈ S³ (antipodal to North Pole). -/
theorem stereoInv_origin :
    stereoInvZ1 0 = -1 ∧ stereoInvZ2 0 = 0 := by
  have hr0 : normSqR3 (0 : Fin 3 → ℝ) = 0 := by
    simp [normSqR3, dotProduct]
  constructor <;> apply Complex.ext <;>
    simp [stereoInvZ1_re, stereoInvZ1_im, stereoInvZ2_re, stereoInvZ2_im, hr0]

/-- Theorem 258.13: Composed Hopf field at the origin x = 0 points to the S² North Pole (0, 0, 1). -/
theorem hopfR3_origin_north_pole :
    hopfR3 0 = ![0, 0, 1] := by
  rcases stereoInv_origin with ⟨h1, h2⟩
  simp only [hopfR3, h1, h2]
  ext i
  fin_cases i <;> simp [hopfMap, Complex.normSq_apply]

/-- Theorem 258.14: Entire x₀-axis {(t, 0, 0) | t ∈ ℝ} maps to the S² North Pole (0, 0, 1). -/
theorem hopfR3_x0_axis_fiber (t : ℝ) :
    hopfR3 ![t, 0, 0] = ![0, 0, 1] := by
  have hz2 : stereoInvZ2 ![t, 0, 0] = 0 := by
    apply Complex.ext <;> simp [stereoInvZ2_re, stereoInvZ2_im]
  have hs : isOnS3 (stereoInvZ1 ![t, 0, 0]) (stereoInvZ2 ![t, 0, 0]) :=
    stereoInv_on_S3 ![t, 0, 0]
  rw [hz2] at hs
  have hn1 : Complex.normSq (stereoInvZ1 ![t, 0, 0]) = 1 := by
    simpa [isOnS3, Complex.normSq_zero] using hs
  simp only [hopfR3, hz2]
  ext i
  fin_cases i <;> simp [hopfMap, hn1]

/-- Theorem 258.15: Unit core ring {(0, cos θ, sin θ)} in the (x₁, x₂)-plane lifts to z₁ = 0. -/
theorem stereoInv_core_ring_z1_zero (θ : ℝ) :
    stereoInvZ1 ![0, Real.cos θ, Real.sin θ] = 0 := by
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hr1 : normSqR3 ![0, Real.cos θ, Real.sin θ] = 1 := by
    simp [normSqR3, dotProduct, Fin.sum_univ_three]
    linear_combination htrig
  apply Complex.ext
  · simp [stereoInvZ1_re, hr1]
  · simp [stereoInvZ1_im]

/-- Theorem 258.16: Unit core ring {(0, cos θ, sin θ)} maps to the S² South Pole (0, 0, -1). -/
theorem hopfR3_core_ring_south_pole (θ : ℝ) :
    hopfR3 ![0, Real.cos θ, Real.sin θ] = ![0, 0, -1] := by
  have hz1 : stereoInvZ1 ![0, Real.cos θ, Real.sin θ] = 0 :=
    stereoInv_core_ring_z1_zero θ
  have hs : isOnS3 (stereoInvZ1 ![0, Real.cos θ, Real.sin θ])
      (stereoInvZ2 ![0, Real.cos θ, Real.sin θ]) :=
    stereoInv_on_S3 ![0, Real.cos θ, Real.sin θ]
  rw [hz1] at hs
  have hn2 : Complex.normSq (stereoInvZ2 ![0, Real.cos θ, Real.sin θ]) = 1 := by
    simpa [isOnS3, Complex.normSq_zero] using hs
  simp only [hopfR3, hz1]
  ext i
  fin_cases i <;> simp [hopfMap, hn2]

/-- Theorem 258.17: Unit sphere |x| = 1 in ℝ³ maps to the S² z-coordinate (H ∘ σ⁻¹)(x)₂ = 2 x₀² - 1. -/
theorem hopfR3_unit_sphere_z_coord (x : Fin 3 → ℝ) (hx : normSqR3 x = 1) :
    hopfR3 x 2 = 2 * x 0 ^ 2 - 1 := by
  have hz1_re : (stereoInvZ1 x).re = 0 := by
    rw [stereoInvZ1_re, hx]
    norm_num
  have hz1_im : (stereoInvZ1 x).im = x 0 := by
    rw [stereoInvZ1_im, hx]
    ring
  have hs : isOnS3 (stereoInvZ1 x) (stereoInvZ2 x) := stereoInv_on_S3 x
  have hn2 : Complex.normSq (stereoInvZ2 x) = 1 - Complex.normSq (stereoInvZ1 x) := by
    have := hs
    simp only [isOnS3] at this
    linarith
  have hn1 : Complex.normSq (stereoInvZ1 x) = x 0 ^ 2 := by
    rw [Complex.normSq_apply, hz1_re, hz1_im]
    ring
  simp [hopfR3, hopfMap, hn2, hn1]
  ring

/-- Theorem 258.18: Conformal inversion x ↦ x / |x|² on ℝ³ \ {0} negates Re(z₁) while fixing Im(z₁). -/
theorem stereoInv_conformal_inversion_z1 (x : Fin 3 → ℝ) (hx : normSqR3 x ≠ 0) :
    stereoInvZ1 (conformalInversionR3 x) = -star (stereoInvZ1 x) := by
  have hr_inv : normSqR3 (conformalInversionR3 x) = 1 / normSqR3 x := by
    have hrx : normSqR3 x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
      simp [normSqR3, dotProduct, Fin.sum_univ_three]
    simp [normSqR3, conformalInversionR3, dotProduct, Fin.sum_univ_three]
    field_simp [hx]
    nlinarith [hrx]
  have hden : normSqR3 x + 1 ≠ 0 := (stereoInv_denom_pos x).ne'
  have hden' : 1 + normSqR3 x ≠ 0 := by linarith [stereoInv_denom_pos x]
  apply Complex.ext
  · rw [stereoInvZ1_re, hr_inv, Complex.neg_re, Complex.star_def, Complex.conj_re, stereoInvZ1_re]
    field_simp [hx, hden, hden']
    ring
  · rw [stereoInvZ1_im, hr_inv, Complex.neg_im, Complex.star_def, Complex.conj_im, stereoInvZ1_im]
    have hx0 : conformalInversionR3 x 0 = x 0 / normSqR3 x := by simp [conformalInversionR3]
    rw [hx0]
    field_simp [hx, hden, hden']
    ring

/-- Theorem 258.19: Conformal inversion x ↦ x / |x|² fixes the second S³ spinor component z₂. -/
theorem stereoInv_conformal_inversion_z2 (x : Fin 3 → ℝ) (hx : normSqR3 x ≠ 0) :
    stereoInvZ2 (conformalInversionR3 x) = stereoInvZ2 x := by
  have hr_inv : normSqR3 (conformalInversionR3 x) = 1 / normSqR3 x := by
    have hrx : normSqR3 x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
      simp [normSqR3, dotProduct, Fin.sum_univ_three]
    simp [normSqR3, conformalInversionR3, dotProduct, Fin.sum_univ_three]
    field_simp [hx]
    nlinarith [hrx]
  have hden : normSqR3 x + 1 ≠ 0 := (stereoInv_denom_pos x).ne'
  have hden' : 1 + normSqR3 x ≠ 0 := by linarith [stereoInv_denom_pos x]
  apply Complex.ext
  · rw [stereoInvZ2_re, hr_inv, stereoInvZ2_re]
    have hx1 : conformalInversionR3 x 1 = x 1 / normSqR3 x := by simp [conformalInversionR3]
    rw [hx1]
    field_simp [hx, hden, hden']
    ring
  · rw [stereoInvZ2_im, hr_inv, stereoInvZ2_im]
    have hx2 : conformalInversionR3 x 2 = x 2 / normSqR3 x := by simp [conformalInversionR3]
    rw [hx2]
    field_simp [hx, hden, hden']
    ring

/-- Theorem 258.20: Conformal inversion is an involution I(I(x)) = x on ℝ³ \ {0}. -/
theorem conformalInversionR3_involutive (x : Fin 3 → ℝ) (hx : normSqR3 x ≠ 0) :
    conformalInversionR3 (conformalInversionR3 x) = x := by
  have hr_inv : normSqR3 (conformalInversionR3 x) = 1 / normSqR3 x := by
    have hrx : normSqR3 x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
      simp [normSqR3, dotProduct, Fin.sum_univ_three]
    simp [normSqR3, conformalInversionR3, dotProduct, Fin.sum_univ_three]
    field_simp [hx]
    nlinarith [hrx]
  ext i
  fin_cases i <;> dsimp only [conformalInversionR3] <;> rw [hr_inv] <;> simp <;> field_simp [hx]

#print axioms stereoInv_denom_pos
#print axioms stereoInv_on_S3
#print axioms stereoInv_avoids_north_pole
#print axioms stereoInv_ne_north_pole
#print axioms stereoProj_left_inv
#print axioms s3_north_pole_gap_pos
#print axioms stereoProj_norm_sq_add_one
#print axioms stereoInv_right_inv_z1
#print axioms stereoInv_right_inv_z2
#print axioms stereoInv_chordal_distance_identity
#print axioms hopfR3_on_S2
#print axioms stereoInv_origin
#print axioms hopfR3_origin_north_pole
#print axioms hopfR3_x0_axis_fiber
#print axioms stereoInv_core_ring_z1_zero
#print axioms hopfR3_core_ring_south_pole
#print axioms hopfR3_unit_sphere_z_coord
#print axioms stereoInv_conformal_inversion_z1
#print axioms stereoInv_conformal_inversion_z2
#print axioms conformalInversionR3_involutive

end UHFT.TrackII.S3StereographicHopfProjection20
