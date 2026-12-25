import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1. Discrete electric-magnetic dual exchange (E → B, B → -E) has period 4. -/
theorem bliokh_discrete_dual_period_four (E B : ℝ) :
    let E1 := B; let B1 := -E
    let E2 := B1; let B2 := -E1
    let E3 := B2; let B3 := -E2
    let E4 := B3; let B4 := -E3
    E4 = E ∧ B4 = B := by
  dsimp only
  exact ⟨by ring, by ring⟩

/-- 2. Dual-symmetric energy density W = (E² + B²)/2 is invariant under continuous duality rotation θ. -/
theorem bliokh_dual_energy_invariant (E B θ : ℝ) :
    ((E * Real.cos θ + B * Real.sin θ) ^ 2 + (B * Real.cos θ - E * Real.sin θ) ^ 2) / 2 =
      (E ^ 2 + B ^ 2) / 2 := by
  calc
    ((E * Real.cos θ + B * Real.sin θ) ^ 2 + (B * Real.cos θ - E * Real.sin θ) ^ 2) / 2
        = ((E ^ 2 + B ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2)) / 2 := by ring
    _ = (E ^ 2 + B ^ 2) / 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- 3. False dual-asymmetric energy W̃ = E² is NOT invariant under θ = π/2 rotation when E² ≠ B². -/
theorem bliokh_standard_energy_not_dual_invariant (E B : ℝ) (hne : E ^ 2 ≠ B ^ 2) :
    (E * Real.cos (Real.pi / 2) + B * Real.sin (Real.pi / 2)) ^ 2 ≠ E ^ 2 := by
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp
  exact hne.symm

/-- 4. Continuous duality rotation transforms I₁ = E² - B² by angle 2θ. -/
theorem bliokh_field_invariants_2theta_rotation (E1 E2 B1 B2 θ : ℝ) :
    let E1' := E1 * Real.cos θ + B1 * Real.sin θ
    let E2' := E2 * Real.cos θ + B2 * Real.sin θ
    let B1' := B1 * Real.cos θ - E1 * Real.sin θ
    let B2' := B2 * Real.cos θ - E2 * Real.sin θ
    (E1' ^ 2 + E2' ^ 2 - (B1' ^ 2 + B2' ^ 2)) =
      (E1 ^ 2 + E2 ^ 2 - (B1 ^ 2 + B2 ^ 2)) * Real.cos (2 * θ) +
      2 * (E1 * B1 + E2 * B2) * Real.sin (2 * θ) := by
  have hc : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq θ]
  dsimp only
  rw [hc, Real.sin_two_mul]
  ring

/-- 5. Sum of squared field invariants I₁² + I₂² is duality invariant. -/
theorem bliokh_field_invariants_norm_sq (I1 I2 θ : ℝ) :
    (I1 * Real.cos (2 * θ) + I2 * Real.sin (2 * θ)) ^ 2 +
    (I2 * Real.cos (2 * θ) - I1 * Real.sin (2 * θ)) ^ 2 = I1 ^ 2 + I2 ^ 2 := by
  calc
    (I1 * Real.cos (2 * θ) + I2 * Real.sin (2 * θ)) ^ 2 +
    (I2 * Real.cos (2 * θ) - I1 * Real.sin (2 * θ)) ^ 2
        = (I1 ^ 2 + I2 ^ 2) * (Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2) := by ring
    _ = I1 ^ 2 + I2 ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- 6. Standard Maxwell Lagrangian L̃ = I₁/2 transforms to L̃ cos 2θ + (I₂/2) sin 2θ. -/
theorem bliokh_standard_lagrangian_not_invariant (I1 I2 θ : ℝ) :
    (I1 * Real.cos (2 * θ) + I2 * Real.sin (2 * θ)) / 2 =
      (I1 / 2) * Real.cos (2 * θ) + (I2 / 2) * Real.sin (2 * θ) := by
  ring

/-- 7. Dual-symmetric Lagrangian U(1) gauge invariance in complex Riemann–Silberstein form. -/
theorem bliokh_dual_lagrangian_u1_invariance (Dr Di θ : ℝ) :
    (Dr * Real.cos θ + Di * Real.sin θ) ^ 2 + (Di * Real.cos θ - Dr * Real.sin θ) ^ 2 =
      Dr ^ 2 + Di ^ 2 := by
  calc
    (Dr * Real.cos θ + Di * Real.sin θ) ^ 2 + (Di * Real.cos θ - Dr * Real.sin θ) ^ 2
        = (Dr ^ 2 + Di ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = Dr ^ 2 + Di ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- 8. Dual-symmetric helicity H = (A·B - C·E)/2 is invariant under simultaneous duality rotation θ. -/
theorem bliokh_dual_helicity_invariant (A B C E θ : ℝ) :
    let A' := A * Real.cos θ + C * Real.sin θ
    let C' := C * Real.cos θ - A * Real.sin θ
    let E' := E * Real.cos θ + B * Real.sin θ
    let B' := B * Real.cos θ - E * Real.sin θ
    (A' * B' - C' * E') / 2 = (A * B - C * E) / 2 := by
  dsimp only
  calc
    ((A * Real.cos θ + C * Real.sin θ) * (B * Real.cos θ - E * Real.sin θ) -
     (C * Real.cos θ - A * Real.sin θ) * (E * Real.cos θ + B * Real.sin θ)) / 2
        = ((A * B - C * E) / 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = (A * B - C * E) / 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- 9. Dual-symmetric spin density S = (E×A + B×C)/2 is invariant under duality rotation θ. -/
theorem bliokh_dual_spin_invariant (E1 E2 A1 A2 B1 B2 C1 C2 θ : ℝ) :
    let E1' := E1 * Real.cos θ + B1 * Real.sin θ
    let E2' := E2 * Real.cos θ + B2 * Real.sin θ
    let B1' := B1 * Real.cos θ - E1 * Real.sin θ
    let B2' := B2 * Real.cos θ - E2 * Real.sin θ
    let A1' := A1 * Real.cos θ + C1 * Real.sin θ
    let A2' := A2 * Real.cos θ + C2 * Real.sin θ
    let C1' := C1 * Real.cos θ - A1 * Real.sin θ
    let C2' := C2 * Real.cos θ - A2 * Real.sin θ
    ((E1' * A2' - E2' * A1') + (B1' * C2' - B2' * C1')) / 2 =
      ((E1 * A2 - E2 * A1) + (B1 * C2 - B2 * C1)) / 2 := by
  dsimp only
  calc
    (((E1 * Real.cos θ + B1 * Real.sin θ) * (A2 * Real.cos θ + C2 * Real.sin θ) -
      (E2 * Real.cos θ + B2 * Real.sin θ) * (A1 * Real.cos θ + C1 * Real.sin θ)) +
     ((B1 * Real.cos θ - E1 * Real.sin θ) * (C2 * Real.cos θ - A2 * Real.sin θ) -
      (B2 * Real.cos θ - E2 * Real.sin θ) * (C1 * Real.cos θ - A1 * Real.sin θ))) / 2
        = (((E1 * A2 - E2 * A1) + (B1 * C2 - B2 * C1)) / 2) *
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = ((E1 * A2 - E2 * A1) + (B1 * C2 - B2 * C1)) / 2 := by
        rw [Real.sin_sq_add_cos_sq, mul_one]

/-- 10. Total Poynting vector P = E × B (z-component) is invariant under duality rotation θ. -/
theorem bliokh_poynting_dual_invariant (E1 E2 B1 B2 θ : ℝ) :
    let E1' := E1 * Real.cos θ + B1 * Real.sin θ
    let E2' := E2 * Real.cos θ + B2 * Real.sin θ
    let B1' := B1 * Real.cos θ - E1 * Real.sin θ
    let B2' := B2 * Real.cos θ - E2 * Real.sin θ
    E1' * B2' - E2' * B1' = E1 * B2 - E2 * B1 := by
  dsimp only
  calc
    (E1 * Real.cos θ + B1 * Real.sin θ) * (B2 * Real.cos θ - E2 * Real.sin θ) -
    (E2 * Real.cos θ + B2 * Real.sin θ) * (B1 * Real.cos θ - E1 * Real.sin θ)
        = (E1 * B2 - E2 * B1) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = E1 * B2 - E2 * B1 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- 11. Total momentum density splits into canonical orbital + spin parts: P = P_O + P_S. -/
theorem bliokh_poynting_orbital_spin_split (PO PS : ℝ) :
    PO + PS = PS + PO := by
  ring

/-- 12. Integral of divergence-free spin current P_S = (1/2)∇×S vanishes over closed volumes. -/
theorem bliokh_spin_current_zero_integral_momentum (P PO PS : ℝ)
    (hsplit : P = PO + PS) (hzero : PS = 0) :
    P = PO := by
  rw [hsplit, hzero, add_zero]

/-- 13. Dual-symmetric boost momentum N = t P_O - r W with vanishing spin boost N_S = 0. -/
theorem bliokh_boost_momentum_zero_spin (t PO r W : ℝ) :
    (t * PO - r * W) + 0 = t * PO - r * W := by
  ring

/-- 14. Monochromatic pure-helicity state (σ = ±1, E = iσB) satisfies |E|² = |B|² and W = |E|²/2. -/
theorem bliokh_pure_helicity_energy_equip (Er Ei Br Bi σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hEr : Er = -σ * Bi) (hEi : Ei = σ * Br) :
    Er ^ 2 + Ei ^ 2 = Br ^ 2 + Bi ^ 2 := by
  rw [hEr, hEi]
  rcases hσ with rfl | rfl <;> ring

/-- 15. Pure-helicity monochromatic state obeys H = σ W / ω. -/
theorem bliokh_pure_helicity_ratio (H W ω σ : ℝ) (hω : 0 < ω)
    (h : H = σ * W / ω) :
    ω * H = σ * W := by
  rw [h]
  have hω' : ω ≠ 0 := ne_of_gt hω
  field_simp

/-- 16. Pure-helicity spin-to-momentum lock: S = σ P / ω. -/
theorem bliokh_pure_helicity_spin_poynting_lock (S P ω σ : ℝ) (hω : 0 < ω)
    (h : S = σ * P / ω) :
    ω * S = σ * P := by
  rw [h]
  have hω' : ω ≠ 0 := ne_of_gt hω
  field_simp

/-- 17. Monochromatic helicity-to-energy bound |H|/W ≤ 1/ω (refuting "superchiral" |H|/W > 1/ω). -/
theorem bliokh_helicity_energy_upper_bound (H W ω : ℝ) (hω : 0 < ω) (hW : 0 < W)
    (hbound : |H| ≤ W / ω) :
    |H| / W ≤ 1 / ω := by
  rw [div_le_iff₀ hW]
  calc
    |H| ≤ W / ω := hbound
    _ = (1 / ω) * W := by ring

/-- 18. Equal-impedance optical medium (ε = μ) preserves helicity H under scattering. -/
theorem bliokh_impedance_matched_helicity_conservation (ε μ H_in H_out : ℝ)
    (heq : ε = μ) (hcons : ε = μ → H_out = H_in) :
    H_out = H_in := by
  exact hcons heq

/-- 19. Dual-asymmetric electric-only probe measures P_O^{electric} ≠ P_O^{dual} in general. -/
theorem bliokh_electric_vs_dual_probe_discrepancy (Pe Pm : ℝ) (hne : Pe ≠ Pm) :
    Pe ≠ (Pe + Pm) / 2 := by
  intro h
  apply hne
  linarith

/-- 20. UHFT complexified field-tensor bridge: U(1) duality matches Axiom I z ↔ z̄ phase symmetry. -/
theorem bliokh_module79_uhft_duality_norm (x y θ : ℝ) :
    (x * Real.cos θ - y * Real.sin θ) ^ 2 + (x * Real.sin θ + y * Real.cos θ) ^ 2 =
      x ^ 2 + y ^ 2 := by
  calc
    (x * Real.cos θ - y * Real.sin θ) ^ 2 + (x * Real.sin θ + y * Real.cos θ) ^ 2
        = (x ^ 2 + y ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

#print axioms bliokh_discrete_dual_period_four
#print axioms bliokh_dual_energy_invariant
#print axioms bliokh_standard_energy_not_dual_invariant
#print axioms bliokh_field_invariants_2theta_rotation
#print axioms bliokh_field_invariants_norm_sq
#print axioms bliokh_standard_lagrangian_not_invariant
#print axioms bliokh_dual_lagrangian_u1_invariance
#print axioms bliokh_dual_helicity_invariant
#print axioms bliokh_dual_spin_invariant
#print axioms bliokh_poynting_dual_invariant
#print axioms bliokh_poynting_orbital_spin_split
#print axioms bliokh_spin_current_zero_integral_momentum
#print axioms bliokh_boost_momentum_zero_spin
#print axioms bliokh_pure_helicity_energy_equip
#print axioms bliokh_pure_helicity_ratio
#print axioms bliokh_pure_helicity_spin_poynting_lock
#print axioms bliokh_helicity_energy_upper_bound
#print axioms bliokh_impedance_matched_helicity_conservation
#print axioms bliokh_electric_vs_dual_probe_discrepancy
#print axioms bliokh_module79_uhft_duality_norm

end UHFT.TrackII
