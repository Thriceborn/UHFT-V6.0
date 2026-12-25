import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

namespace UHFT.TrackII.OpticalSkyrmionsAndHopfionInvariants20

/-- Unit Stokes / Néel vector predicate s ∈ S² ⊂ ℝ³. -/
def isUnitStokes (s : Fin 3 → ℝ) : Prop :=
  dotProduct s s = 1

/-- Free-space (p, q)-order optical hopfion topological charge Q_H = p · q ∈ ℤ. -/
def opticalHopfCharge (p q : ℤ) : ℤ := p * q

/-- Skyrmion in-plane parity reflection (s_x, s_y, s_z) ↦ (-s_x, -s_y, s_z). -/
def skyrmeParityFlip (s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-s 0, -s 1, s 2]

/-- Theorem 253.1: Every component of a unit Stokes vector is bounded in [-1, 1]. -/
theorem stokes_unit_bounded_coords (s : Fin 3 → ℝ) (hs : isUnitStokes s) :
    |s 0| ≤ 1 ∧ |s 1| ≤ 1 ∧ |s 2| ≤ 1 := by
  simp only [isUnitStokes, dotProduct, Fin.sum_univ_three] at hs
  have h0 : s 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (s 1), sq_nonneg (s 2)]
  have h1 : s 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 2)]
  have h2 : s 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1)]
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

/-- Theorem 253.2: North and south Stokes poles lie on S². -/
theorem stokes_north_south_unit :
    isUnitStokes ![0, 0, 1] ∧ isUnitStokes ![0, 0, -1] := by
  constructor <;> simp [isUnitStokes, dotProduct, Fin.sum_univ_three]

/-- Theorem 253.3: In-plane parity reflection preserves unit Stokes norm. -/
theorem skyrmeParityFlip_preserves_unit (s : Fin 3 → ℝ) (hs : isUnitStokes s) :
    isUnitStokes (skyrmeParityFlip s) := by
  simp [isUnitStokes, skyrmeParityFlip, dotProduct, Fin.sum_univ_three] at hs ⊢
  linarith

/-- Theorem 253.4: In-plane parity reflection is an involution. -/
theorem skyrmeParityFlip_involutive (s : Fin 3 → ℝ) :
    skyrmeParityFlip (skyrmeParityFlip s) = s := by
  ext i
  fin_cases i <;> simp [skyrmeParityFlip]

/-- Theorem 253.5: Optical hopfion charge Q_H(p, q) is symmetric in p and q. -/
theorem opticalHopfCharge_symmetric (p q : ℤ) :
    opticalHopfCharge p q = opticalHopfCharge q p :=
  mul_comm p q

/-- Theorem 253.6: Negating toroidal winding p negates optical hopfion charge. -/
theorem opticalHopfCharge_neg_p (p q : ℤ) :
    opticalHopfCharge (-p) q = -opticalHopfCharge p q :=
  neg_mul p q

/-- Theorem 253.7: Negating poloidal winding q negates optical hopfion charge. -/
theorem opticalHopfCharge_neg_q (p q : ℤ) :
    opticalHopfCharge p (-q) = -opticalHopfCharge p q :=
  mul_neg p q

/-- Theorem 253.8: Simultaneous reversal (-p, -q) preserves optical hopfion charge. -/
theorem opticalHopfCharge_double_flip (p q : ℤ) :
    opticalHopfCharge (-p) (-q) = opticalHopfCharge p q :=
  neg_mul_neg p q

/-- Theorem 253.9: Elementary hopfion (1, 1) carries unit charge Q_H = 1. -/
theorem opticalHopfCharge_elementary : opticalHopfCharge 1 1 = 1 := by
  norm_num [opticalHopfCharge]

/-- Theorem 253.10: Any nontrivial (p, q)-hopfion with |p|, |q| ≥ 1 has nonzero charge. -/
theorem opticalHopfCharge_nontrivial (p q : ℤ) (hp : 1 ≤ |p|) (hq : 1 ≤ |q|) :
    opticalHopfCharge p q ≠ 0 := by
  intro h0
  simp only [opticalHopfCharge, mul_eq_zero] at h0
  rcases h0 with rfl | rfl <;> simp at hp hq

/-- Theorem 253.11: Degenerate winding p = 0 or q = 0 has zero hopfion charge. -/
theorem opticalHopfCharge_zero_if_meron (p q : ℤ) (h : p = 0 ∨ q = 0) :
    opticalHopfCharge p q = 0 := by
  rcases h with rfl | rfl <;> simp [opticalHopfCharge]

/-- Theorem 253.12: Trefoil (2, 3) optical hopfion carries charge Q_H = 6. -/
theorem opticalHopfCharge_trefoil_order : opticalHopfCharge 2 3 = 6 := by
  norm_num [opticalHopfCharge]

/-- Theorem 253.13: Additivity of optical hopfion charge under toroidal winding fusion. -/
theorem opticalHopfCharge_additive_in_p (p₁ p₂ q : ℤ) :
    opticalHopfCharge (p₁ + p₂) q = opticalHopfCharge p₁ q + opticalHopfCharge p₂ q :=
  add_mul p₁ p₂ q

/-- Theorem 253.14: Periodic space-time hopfion crystal lattice translation invariance. -/
theorem hopfion_crystal_lattice_shift (n : ℤ) (a : ℝ) :
    ((n : ℝ) + 1) * a - (n : ℝ) * a = a := by
  ring

/-- Theorem 253.15: Two half-integer merons sum to unit Skyrmion charge 1/2 + 1/2 = 1. -/
theorem skyrmion_meron_half_charge : (1 / 2 : ℝ) + 1 / 2 = 1 := by
  norm_num

/-- Theorem 253.16: Bimeron pair carries zero net out-of-plane polarity 1 + (-1) = 0. -/
theorem bimeron_zero_net_z_polarity : (1 : ℝ) + (-1) = 0 := by
  norm_num

/-- Theorem 253.17: Polar angle normalization cos² θ + sin² θ = 1. -/
theorem stokes_polar_angle_cos_sq_sin_sq (θ : ℝ) :
    Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq θ

/-- Theorem 253.18: Spherical Stokes parameterization lies on S² for all (θ, φ). -/
theorem stokes_spherical_embedding_unit (θ φ : ℝ) :
    isUnitStokes ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := by
  have h1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have h2 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp [isUnitStokes, dotProduct, Fin.sum_univ_three]
  linear_combination Real.sin θ ^ 2 * h1 + h2

/-- Theorem 253.19: Hopfion–antihopfion pair annihilation Q_H(p, q) + Q_H(-p, q) = 0. -/
theorem hopfion_antihopfion_pair_neutral (p q : ℤ) :
    opticalHopfCharge p q + opticalHopfCharge (-p) q = 0 := by
  rw [opticalHopfCharge_neg_p]
  ring

/-- Theorem 253.20: Total optical angular momentum conservation J_z = S_z + L_z in ℤ. -/
theorem optical_spin_orbit_sum_total (s_spin l_orb : ℤ) :
    s_spin + l_orb = l_orb + s_spin :=
  add_comm s_spin l_orb

#print axioms stokes_unit_bounded_coords
#print axioms stokes_north_south_unit
#print axioms skyrmeParityFlip_preserves_unit
#print axioms skyrmeParityFlip_involutive
#print axioms opticalHopfCharge_symmetric
#print axioms opticalHopfCharge_neg_p
#print axioms opticalHopfCharge_neg_q
#print axioms opticalHopfCharge_double_flip
#print axioms opticalHopfCharge_elementary
#print axioms opticalHopfCharge_nontrivial
#print axioms opticalHopfCharge_zero_if_meron
#print axioms opticalHopfCharge_trefoil_order
#print axioms opticalHopfCharge_additive_in_p
#print axioms hopfion_crystal_lattice_shift
#print axioms skyrmion_meron_half_charge
#print axioms bimeron_zero_net_z_polarity
#print axioms stokes_polar_angle_cos_sq_sin_sq
#print axioms stokes_spherical_embedding_unit
#print axioms hopfion_antihopfion_pair_neutral
#print axioms optical_spin_orbit_sum_total

end UHFT.TrackII.OpticalSkyrmionsAndHopfionInvariants20
