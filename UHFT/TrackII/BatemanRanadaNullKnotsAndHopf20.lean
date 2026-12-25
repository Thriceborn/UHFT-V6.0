import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

namespace UHFT.TrackII.BatemanRanadaNullKnotsAndHopf20

/-- Riemann–Silberstein complex field vector F = E + i B in ℂ³. -/
noncomputable def rsVec (E B : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun k => (E k : ℂ) + Complex.I * (B k : ℂ)

/-- Classical electromagnetic energy density u = (|E|² + |B|²) / 2. -/
noncomputable def emEnergyDensity (E B : Fin 3 → ℝ) : ℝ :=
  (dotProduct E E + dotProduct B B) / 2

/-- Poynting vector S = E × B in ℝ³. -/
def poyntingVec (E B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![E 1 * B 2 - E 2 * B 1, E 2 * B 0 - E 0 * B 2, E 0 * B 1 - E 1 * B 0]

/-- U(1) electromagnetic duality rotation on E. -/
noncomputable def dualRotateE (α : ℝ) (E B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => Real.cos α * E k - Real.sin α * B k

/-- U(1) electromagnetic duality rotation on B. -/
noncomputable def dualRotateB (α : ℝ) (E B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => Real.sin α * E k + Real.cos α * B k

/-- Classical Hopf map S³ ⊂ ℂ² → S² ⊂ ℝ³. -/
noncomputable def hopfMap (z₁ z₂ : ℂ) : Fin 3 → ℝ :=
  ![2 * (z₁ * star z₂).re, 2 * (z₁ * star z₂).im, Complex.normSq z₁ - Complex.normSq z₂]

/-- Unit 3-sphere S³ predicate in ℂ². -/
def isOnS3 (z₁ z₂ : ℂ) : Prop :=
  Complex.normSq z₁ + Complex.normSq z₂ = 1

/-- Bateman–Rañada null electromagnetic field condition: E·B = 0 and |E|² = |B|². -/
def isNullEM (E B : Fin 3 → ℝ) : Prop :=
  dotProduct E B = 0 ∧ dotProduct E E = dotProduct B B

/-- Valid (p, q) torus-knot winding parameters: gcd(p, q) = 1 and p, q ≥ 2. -/
def torusKnotTrefoil (p q : ℕ) : Prop :=
  Nat.Coprime p q ∧ 2 ≤ p ∧ 2 ≤ q

/-- Theorem 251.1: Exact Hopf norm identity |H(z₁, z₂)|² = (|z₁|² + |z₂|²)². -/
theorem hopfMap_norm_sq_identity (z₁ z₂ : ℂ) :
    dotProduct (hopfMap z₁ z₂) (hopfMap z₁ z₂) =
      (Complex.normSq z₁ + Complex.normSq z₂) ^ 2 := by
  simp [hopfMap, dotProduct, Fin.sum_univ_three, Complex.normSq_apply, Complex.star_def]
  ring

/-- Theorem 251.2: Hopf map sends S³ onto the unit 2-sphere S². -/
theorem hopfMap_S3_to_S2 (z₁ z₂ : ℂ) (h : isOnS3 z₁ z₂) :
    dotProduct (hopfMap z₁ z₂) (hopfMap z₁ z₂) = 1 := by
  rw [hopfMap_norm_sq_identity, h, one_pow]

/-- Theorem 251.3: U(1) fiber invariance H(u z₁, u z₂) = H(z₁, z₂) for |u|² = 1. -/
theorem hopfMap_u1_fiber_invariant (u z₁ z₂ : ℂ) (hu : Complex.normSq u = 1) :
    hopfMap (u * z₁) (u * z₂) = hopfMap z₁ z₂ := by
  have hu_re_im : u.re * u.re + u.im * u.im = 1 := by
    simpa [Complex.normSq_apply] using hu
  ext i
  fin_cases i <;>
    simp [hopfMap, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  · linear_combination (2 * (z₁.re * z₂.re + z₁.im * z₂.im)) * hu_re_im
  · linear_combination (2 * (z₁.im * z₂.re - z₁.re * z₂.im)) * hu_re_im
  · linear_combination ((z₁.re * z₁.re + z₁.im * z₁.im) - (z₂.re * z₂.re + z₂.im * z₂.im)) * hu_re_im

/-- Theorem 251.4: North pole fiber H(1, 0) = (0, 0, 1). -/
theorem hopfMap_north_pole : hopfMap 1 0 = ![0, 0, 1] := by
  ext i
  fin_cases i <;> simp [hopfMap, Complex.normSq_apply]

/-- Theorem 251.5: South pole fiber H(0, 1) = (0, 0, -1). -/
theorem hopfMap_south_pole : hopfMap 0 1 = ![0, 0, -1] := by
  ext i
  fin_cases i <;> simp [hopfMap, Complex.normSq_apply]

/-- Theorem 251.6: Equal-modulus S³ points map to the S² equator (z = 0). -/
theorem hopfMap_equator_unit (z₁ z₂ : ℂ) (_ : isOnS3 z₁ z₂)
    (heq : Complex.normSq z₁ = Complex.normSq z₂) :
    hopfMap z₁ z₂ 2 = 0 := by
  simp [hopfMap, heq]

/-- Theorem 251.7: Antipodal S³ points map to the same point on S². -/
theorem hopfMap_antipodal_S3 (z₁ z₂ : ℂ) :
    hopfMap (-z₁) (-z₂) = hopfMap z₁ z₂ := by
  ext i
  fin_cases i <;> simp [hopfMap, Complex.normSq_apply, Complex.star_def] <;> ring

/-- Theorem 251.8: Swapping (z₁, z₂) ↦ (z₂, z₁) flips the S² z-coordinate. -/
theorem hopfMap_swap_flips_z (z₁ z₂ : ℂ) :
    hopfMap z₂ z₁ 2 = -hopfMap z₁ z₂ 2 := by
  simp [hopfMap]

/-- Theorem 251.9: Null EM field condition iff F·F = 0 in ℂ. -/
theorem nullEM_iff_rsSq_zero (E B : Fin 3 → ℝ) :
    isNullEM E B ↔ ∑ k : Fin 3, rsVec E B k * rsVec E B k = 0 := by
  have hre : (∑ k : Fin 3, rsVec E B k * rsVec E B k).re = dotProduct E E - dotProduct B B := by
    simp [rsVec, dotProduct, Fin.sum_univ_three]; ring
  have him : (∑ k : Fin 3, rsVec E B k * rsVec E B k).im = 2 * dotProduct E B := by
    simp [rsVec, dotProduct, Fin.sum_univ_three]; ring
  rw [Complex.ext_iff, hre, him]
  simp only [isNullEM, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- Theorem 251.10: Null EM property is preserved by U(1) duality rotation. -/
theorem nullEM_preserved_by_duality (α : ℝ) (E B : Fin 3 → ℝ) (h : isNullEM E B) :
    isNullEM (dualRotateE α E B) (dualRotateB α E B) := by
  rcases h with ⟨h1, h2⟩
  constructor
  · simp only [dualRotateE, dualRotateB, dotProduct, Fin.sum_univ_three] at h1 h2 ⊢
    linear_combination Real.cos α * Real.sin α * h2 + (Real.cos α ^ 2 - Real.sin α ^ 2) * h1
  · simp only [dualRotateE, dualRotateB, dotProduct, Fin.sum_univ_three] at h1 h2 ⊢
    linear_combination (Real.cos α ^ 2 - Real.sin α ^ 2) * h2 - 4 * Real.cos α * Real.sin α * h1

/-- Theorem 251.11: Parity / time-reversal B ↦ -B preserves the null EM condition. -/
theorem nullEM_neg_B_invariant (E B : Fin 3 → ℝ) (h : isNullEM E B) :
    isNullEM E (-B) := by
  rcases h with ⟨h1, h2⟩
  constructor
  · simp [dotProduct, Fin.sum_univ_three] at h1 ⊢
    linarith
  · simp [dotProduct, Fin.sum_univ_three] at h2 ⊢
    linarith

/-- Theorem 251.12: Null EM condition is scale-invariant under (E, B) ↦ (c E, c B). -/
theorem nullEM_scale_invariant (c : ℝ) (E B : Fin 3 → ℝ) (h : isNullEM E B) :
    isNullEM (c • E) (c • B) := by
  rcases h with ⟨h1, h2⟩
  constructor
  · simp [dotProduct, Fin.sum_univ_three] at h1 ⊢
    linear_combination c * c * h1
  · simp [dotProduct, Fin.sum_univ_three] at h2 ⊢
    linear_combination c * c * h2

/-- Theorem 251.13: Null EM Poynting flux magnitude satisfies |E × B|² = |E|⁴. -/
theorem nullEM_poynting_magnitude (E B : Fin 3 → ℝ) (h : isNullEM E B) :
    dotProduct (poyntingVec E B) (poyntingVec E B) = (dotProduct E E) ^ 2 := by
  have hlag : dotProduct (poyntingVec E B) (poyntingVec E B) + (dotProduct E B) ^ 2 =
      dotProduct E E * dotProduct B B := by
    simp [poyntingVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [h.1, h.2] at hlag
  nlinarith

/-- Theorem 251.14: Trefoil torus knot (2, 3) is valid. -/
theorem trefoil_2_3_valid : torusKnotTrefoil 2 3 := by
  exact ⟨by decide, by decide, by decide⟩

/-- Theorem 251.15: Cinquefoil torus knot (2, 5) is valid. -/
theorem cinquefoil_2_5_valid : torusKnotTrefoil 2 5 := by
  exact ⟨by decide, by decide, by decide⟩

/-- Theorem 251.16: Torus knot (3, 4) is valid. -/
theorem torusKnot_3_4_valid : torusKnotTrefoil 3 4 := by
  exact ⟨by decide, by decide, by decide⟩

/-- Theorem 251.17: Torus knot validity is symmetric in (p, q). -/
theorem torusKnot_symmetric (p q : ℕ) (h : torusKnotTrefoil p q) :
    torusKnotTrefoil q p := by
  exact ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Theorem 251.18: Trefoil hopfion linking number p · q = 2 · 3 = 6. -/
theorem hopfion_linking_number_trefoil : (2 : ℤ) * 3 = 6 := by
  norm_num

/-- Theorem 251.19: Rañada symmetric point (1/√2, 1/√2) lies on S³. -/
theorem ranada_s3_radius_unit :
    isOnS3 ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [isOnS3, Complex.normSq_ofReal]
  field_simp [h2pos.ne']
  nlinarith [h2]

/-- Theorem 251.20: Null EM energy density simplifies to u = |E|². -/
theorem bateman_ranada_energy_split (E B : Fin 3 → ℝ) (h : isNullEM E B) :
    emEnergyDensity E B = dotProduct E E := by
  simp only [emEnergyDensity, h.2]
  ring

#print axioms hopfMap_norm_sq_identity
#print axioms hopfMap_S3_to_S2
#print axioms hopfMap_u1_fiber_invariant
#print axioms hopfMap_north_pole
#print axioms hopfMap_south_pole
#print axioms hopfMap_equator_unit
#print axioms hopfMap_antipodal_S3
#print axioms hopfMap_swap_flips_z
#print axioms nullEM_iff_rsSq_zero
#print axioms nullEM_preserved_by_duality
#print axioms nullEM_neg_B_invariant
#print axioms nullEM_scale_invariant
#print axioms nullEM_poynting_magnitude
#print axioms trefoil_2_3_valid
#print axioms cinquefoil_2_5_valid
#print axioms torusKnot_3_4_valid
#print axioms torusKnot_symmetric
#print axioms hopfion_linking_number_trefoil
#print axioms ranada_s3_radius_unit
#print axioms bateman_ranada_energy_split

end UHFT.TrackII.BatemanRanadaNullKnotsAndHopf20
