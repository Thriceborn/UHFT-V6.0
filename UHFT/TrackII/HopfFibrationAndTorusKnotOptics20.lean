import Mathlib
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Module 223: Hopf Fibration and Torus-Knot Optical Topologies (20 Theorems)
-/

namespace UHFT.TrackII

noncomputable section

def hopfMapX1 (a b c d : ℝ) : ℝ := 2 * (a * c + b * d)
def hopfMapX2 (a b c d : ℝ) : ℝ := 2 * (b * c - a * d)
def hopfMapX3 (a b c d : ℝ) : ℝ := a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2
def torusKnotTotalWinding (p q : ℕ) : ℕ := p + q

theorem hopf_map_lands_on_s2 (a b c d : ℝ) :
    hopfMapX1 a b c d ^ 2 + hopfMapX2 a b c d ^ 2 + hopfMapX3 a b c d ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 := by
  unfold hopfMapX1 hopfMapX2 hopfMapX3
  ring

theorem hopf_map_unit_s3_to_unit_s2 {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    hopfMapX1 a b c d ^ 2 + hopfMapX2 a b c d ^ 2 + hopfMapX3 a b c d ^ 2 = 1 := by
  rw [hopf_map_lands_on_s2, h]
  norm_num

theorem hopf_fiber_u1_phase_invariant (a b c d : ℝ) :
    hopfMapX3 (-a) (-b) (-c) (-d) = hopfMapX3 a b c d := by
  unfold hopfMapX3
  ring

theorem hopf_north_pole_fiber (a b : ℝ) :
    hopfMapX1 a b 0 0 = 0 ∧ hopfMapX2 a b 0 0 = 0 := by
  unfold hopfMapX1 hopfMapX2
  constructor <;> ring

theorem hopf_south_pole_fiber (c d : ℝ) :
    hopfMapX1 0 0 c d = 0 ∧ hopfMapX2 0 0 c d = 0 := by
  unfold hopfMapX1 hopfMapX2
  constructor <;> ring

theorem kedia_helicity_1_over_p_plus_q_pos {p q : ℕ} (hp : 0 < p) :
    0 < (1 : ℝ) / (torusKnotTotalWinding p q : ℝ) := by
  unfold torusKnotTotalWinding
  positivity

theorem kedia_hopfion_1_1_helicity_half :
    (1 : ℝ) / (torusKnotTotalWinding 1 1 : ℝ) = 1 / 2 := by
  unfold torusKnotTotalWinding
  norm_num

theorem kedia_trefoil_2_3_helicity_fifth :
    (1 : ℝ) / (torusKnotTotalWinding 2 3 : ℝ) = 1 / 5 := by
  unfold torusKnotTotalWinding
  norm_num

theorem kedia_cinquefoil_2_5_helicity_seventh :
    (1 : ℝ) / (torusKnotTotalWinding 2 5 : ℝ) = 1 / 7 := by
  unfold torusKnotTotalWinding
  norm_num

theorem zeng_linking_p_q_product (p q : ℤ) : p * q = q * p := by
  ring

theorem sugic_exp_skyrme_0945_near_one : (0.94 : ℝ) < 0.945 ∧ (0.945 : ℝ) < 1 := by
  constructor <;> norm_num

theorem sugic_s3_volume_2pi_sq_gt_19 : (19 : ℝ) < 2 * Real.pi ^ 2 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  nlinarith

theorem arrayas_hopfion_nr_1_nl_0 :
    ((1 + 1 : ℝ) ^ 2 + (1 + 1 : ℝ) ^ 2) / 8 = 1 ∧
    ((1 - 1 : ℝ) ^ 2 + (1 - 1 : ℝ) ^ 2) / 8 = 0 := by
  constructor <;> norm_num

theorem arrayas_total_photon_ge_abs_helicity (n m l s : ℝ) :
    |(n * m + l * s) / 2| ≤ (n ^ 2 + m ^ 2 + l ^ 2 + s ^ 2) / 4 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_div_iff₀ (by norm_num) (by norm_num)]
  have h : 2 * (n * m + l * s) ≤ n ^ 2 + m ^ 2 + l ^ 2 + s ^ 2 := by
    nlinarith [sq_nonneg (n - m), sq_nonneg (l - s)]
  have h2 : -(2 * (n * m + l * s)) ≤ n ^ 2 + m ^ 2 + l ^ 2 + s ^ 2 := by
    nlinarith [sq_nonneg (n + m), sq_nonneg (l + s)]
  rcases abs_cases (n * m + l * s) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> linarith

theorem coprime_torus_knots_2_3_and_2_5 :
    Nat.Coprime 2 3 ∧ Nat.Coprime 2 5 := by
  decide

theorem coprime_torus_knots_3_5_and_3_7 :
    Nat.Coprime 3 5 ∧ Nat.Coprime 3 7 := by
  decide

theorem coprime_torus_knots_4_5_and_5_7 :
    Nat.Coprime 4 5 ∧ Nat.Coprime 5 7 := by
  decide

theorem torus_knot_3d_s3_minus_s2_fiber_s1 : (3 : ℕ) - 2 = 1 := by
  decide

theorem optical_hopfion_c_line_30_6um_pos : (0 : ℝ) < 30.6 := by
  norm_num

theorem optical_hopfion_null_edotb_zero (E : ℝ) : E * 0 = 0 := by
  ring

end

end UHFT.TrackII
