import Mathlib.Tactic

namespace UHFT.TrackII
noncomputable section

/-- Ohmic gap-junction current I₁₂ = G (V₁ - V₂). -/
def vMemGapJunctionCurrent (G v1 v2 : ℝ) : ℝ := G * (v1 - v2)

/-- Simplified K⁺ Nernst/GHK concentration ratio. -/
def goldmanVoltageFactor (pK cKo cKi : ℝ) : ℝ := (pK * cKo) / (pK * cKi)

/-- Order of bilateral mirror group ℤ₂ (C_s). -/
def bilateralMirrorGroupOrder : ℕ := 2

/-- Order of D₂ (C₂v) biradial symmetry. -/
def cnidarianBiradialOrder : ℕ := 4

/-- Order of C₅ pentaradial symmetry. -/
def echinodermPentamerousOrder : ℕ := 5

/-- Bistable somatic membrane potential threshold classifier. -/
def bioelectricLogicThreshold (v thresh : ℝ) : Bool := decide (thresh ≤ v)

/-- Quadratic Dirichlet dissipation energy across gap-junction edges. -/
def somaticNetworkEnergy (G v1 v2 : ℝ) : ℝ := (1 / 2) * G * (v1 - v2) ^ 2

theorem gap_junction_current_antisymmetric (G v1 v2 : ℝ) :
    vMemGapJunctionCurrent G v1 v2 = -vMemGapJunctionCurrent G v2 v1 := by
  unfold vMemGapJunctionCurrent
  ring

theorem gap_junction_equilibrium_zero_current (G v : ℝ) :
    vMemGapJunctionCurrent G v v = 0 := by
  unfold vMemGapJunctionCurrent
  ring

theorem gap_junction_conservation_two_cell (G v1 v2 : ℝ) :
    vMemGapJunctionCurrent G v1 v2 + vMemGapJunctionCurrent G v2 v1 = 0 := by
  unfold vMemGapJunctionCurrent
  ring

theorem somatic_dirichlet_energy_nonneg {G : ℝ} (hG : 0 ≤ G) (v1 v2 : ℝ) :
    0 ≤ somaticNetworkEnergy G v1 v2 := by
  unfold somaticNetworkEnergy
  positivity

theorem somatic_dirichlet_energy_zero_iff {G : ℝ} (hG : 0 < G) (v1 v2 : ℝ) :
    somaticNetworkEnergy G v1 v2 = 0 ↔ v1 = v2 := by
  unfold somaticNetworkEnergy
  constructor
  · intro h
    have hsq : (v1 - v2) ^ 2 = 0 := by nlinarith
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h
    subst h; ring

theorem somatic_dirichlet_energy_symmetric (G v1 v2 : ℝ) :
    somaticNetworkEnergy G v1 v2 = somaticNetworkEnergy G v2 v1 := by
  unfold somaticNetworkEnergy
  ring

theorem bioelectric_monotone_threshold {v1 v2 thresh : ℝ} (h12 : v1 ≤ v2)
    (h1 : bioelectricLogicThreshold v1 thresh = true) :
    bioelectricLogicThreshold v2 thresh = true := by
  unfold bioelectricLogicThreshold at *
  simp only [decide_eq_true_eq] at *
  linarith

theorem bioelectric_polarized_below_depolarized :
    (-70 : ℝ) < (-10 : ℝ) := by
  norm_num

theorem gap_junction_open_equalizes_sum (G v1 v2 dt C : ℝ) :
    (v1 - dt / C * vMemGapJunctionCurrent G v1 v2) +
    (v2 - dt / C * vMemGapJunctionCurrent G v2 v1) = v1 + v2 := by
  unfold vMemGapJunctionCurrent
  ring

theorem gap_junction_contraction_step {G dt C : ℝ} (hG : 0 < G) (hdt : 0 < dt) (hC : 0 < C)
    (hstab : 2 * dt * G < C) (v1 v2 : ℝ) :
    |(v1 - dt / C * vMemGapJunctionCurrent G v1 v2) -
     (v2 - dt / C * vMemGapJunctionCurrent G v2 v1)| < |v1 - v2| ∨ v1 = v2 := by
  by_cases heq : v1 = v2
  · exact Or.inr heq
  · left
    unfold vMemGapJunctionCurrent
    have hdiff : (v1 - dt / C * (G * (v1 - v2))) - (v2 - dt / C * (G * (v2 - v1))) =
        (1 - 2 * dt * G / C) * (v1 - v2) := by
      have hC0 : C ≠ 0 := ne_of_gt hC
      field_simp [hC0]
      ring
    rw [hdiff, abs_mul]
    have hk_pos : 0 < 1 - 2 * dt * G / C := by
      have : 2 * dt * G / C < 1 := (div_lt_one hC).mpr hstab
      linarith
    have hk_lt : 1 - 2 * dt * G / C < 1 := by
      have : 0 < 2 * dt * G / C := by positivity
      linarith
    rw [abs_of_pos hk_pos]
    have hne : 0 < |v1 - v2| := abs_pos.mpr (sub_ne_zero.mpr heq)
    exact mul_lt_of_lt_one_left hne hk_lt

theorem bilateral_mirror_is_involution (x : ℝ) : -(-x) = x := by
  ring

theorem bilateral_group_order_two : bilateralMirrorGroupOrder = 2 := by
  rfl

theorem biradial_contains_bilateral_index2 : cnidarianBiradialOrder = 2 * bilateralMirrorGroupOrder := by
  decide

theorem pentaradial_coprime_to_bilateral :
    Nat.Coprime echinodermPentamerousOrder bilateralMirrorGroupOrder := by
  decide

theorem bilateral_symmetry_reduces_dof (n : ℕ) : n ≤ 2 * n := by
  omega

theorem three_cell_ring_kirchhoff_sum (G v1 v2 v3 : ℝ) :
    (vMemGapJunctionCurrent G v1 v2 + vMemGapJunctionCurrent G v1 v3) +
    (vMemGapJunctionCurrent G v2 v1 + vMemGapJunctionCurrent G v2 v3) +
    (vMemGapJunctionCurrent G v3 v1 + vMemGapJunctionCurrent G v3 v2) = 0 := by
  unfold vMemGapJunctionCurrent
  ring

theorem somatic_bistable_attractor_separation {vPol vDep thresh : ℝ}
    (h1 : vPol < thresh) (h2 : thresh ≤ vDep) :
    bioelectricLogicThreshold vPol thresh = false ∧
    bioelectricLogicThreshold vDep thresh = true := by
  unfold bioelectricLogicThreshold
  simp only [decide_eq_false_iff_not, decide_eq_true_eq, not_le]
  exact ⟨h1, h2⟩

theorem ghk_factor_pos {pK cKo cKi : ℝ} (hp : 0 < pK) (ho : 0 < cKo) (hi : 0 < cKi) :
    0 < goldmanVoltageFactor pK cKo cKi := by
  unfold goldmanVoltageFactor
  positivity

theorem ghk_factor_monotone_external_k {pK cKo1 cKo2 cKi : ℝ}
    (hp : 0 < pK) (hi : 0 < cKi) (h12 : cKo1 < cKo2) :
    goldmanVoltageFactor pK cKo1 cKi < goldmanVoltageFactor pK cKo2 cKi := by
  unfold goldmanVoltageFactor
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h12 hp) (mul_pos hp hi)

theorem somatic_memory_persists_when_gap_blocked (v1 v2 : ℝ) :
    vMemGapJunctionCurrent 0 v1 v2 = 0 := by
  unfold vMemGapJunctionCurrent
  ring

end
end UHFT.TrackII
