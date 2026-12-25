import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

namespace UHFT.TrackII

noncomputable section

/-- Arrayás & Trueba (2018) net helicity `N_R - N_L = (n m + l s) / 2`. -/
def arrayasHelicitySum (n m l s : ℝ) : ℝ := (n * m + l * s) / 2

/-- Total classical photon number `N_R + N_L`. -/
def arrayasTotalN (n m l s : ℝ) : ℝ := (n ^ 2 + m ^ 2 + l ^ 2 + s ^ 2) / 4

/-- Kedia et al. (2013) linked core field-line linking number `2 p q`. -/
def kediaLinkingNumber (p q : ℤ) : ℤ := 2 * p * q

/-- Orthogonal null-field Poynting flux magnitude `|E × B| = E B`. -/
def batemanPoyntingNorm (E B : ℝ) : ℝ := E * B

theorem arrayas_hopfion_helicity_one : arrayasHelicitySum 1 1 1 1 = 1 := by
  unfold arrayasHelicitySum
  norm_num

theorem arrayas_hopfion_total_n_one : arrayasTotalN 1 1 1 1 = 1 := by
  unfold arrayasTotalN
  norm_num

theorem arrayas_anti_hopfion_helicity_neg_one : arrayasHelicitySum 1 (-1) 1 (-1) = -1 := by
  unfold arrayasHelicitySum
  norm_num

theorem arrayas_total_n_nonneg (n m l s : ℝ) :
    0 ≤ arrayasTotalN n m l s := by
  unfold arrayasTotalN
  positivity

theorem arrayas_helicity_bounded_by_total_n (n m l s : ℝ) :
    |arrayasHelicitySum n m l s| ≤ arrayasTotalN n m l s := by
  unfold arrayasHelicitySum arrayasTotalN
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (n + m), sq_nonneg (l + s), sq_nonneg (n - m), sq_nonneg (l - s)]

theorem arrayas_trefoil_2_3_total_n :
    arrayasTotalN 2 3 2 3 = 13 / 2 := by
  unfold arrayasTotalN
  norm_num

theorem arrayas_trefoil_2_3_helicity :
    arrayasHelicitySum 2 3 2 3 = 6 := by
  unfold arrayasHelicitySum
  norm_num

theorem kedia_hopfion_linking_two : kediaLinkingNumber 1 1 = 2 := by
  unfold kediaLinkingNumber
  decide

theorem kedia_trefoil_linking_twelve : kediaLinkingNumber 2 3 = 12 := by
  unfold kediaLinkingNumber
  decide

theorem kedia_cinquefoil_linking_twenty : kediaLinkingNumber 2 5 = 20 := by
  unfold kediaLinkingNumber
  decide

theorem kedia_torus_linking_symmetric (p q : ℤ) :
    kediaLinkingNumber p q = kediaLinkingNumber q p := by
  unfold kediaLinkingNumber
  ring

theorem bateman_null_field_poynting_sq (E : ℝ) :
    batemanPoyntingNorm E E = E ^ 2 := by
  unfold batemanPoyntingNorm
  ring

theorem bateman_rs_vector_norm_sq (E B : ℝ) :
    E ^ 2 + B ^ 2 ≥ 2 * |E * B| := by
  rcases abs_cases (E * B) with ⟨h1, _⟩ | ⟨h1, _⟩
  · nlinarith [sq_nonneg (E - B)]
  · nlinarith [sq_nonneg (E + B)]

theorem bateman_null_field_energy_density_eq (E B : ℝ) (h : E ^ 2 = B ^ 2) :
    (E ^ 2 + B ^ 2) / 2 = E ^ 2 := by
  linarith

theorem bateman_torus_knot_coprime_2_7 : Nat.Coprime 2 7 := by
  decide

theorem bateman_torus_knot_coprime_3_7 : Nat.Coprime 3 7 := by
  decide

theorem bateman_torus_knot_coprime_4_5 : Nat.Coprime 4 5 := by
  decide

theorem bateman_phi_shell_ratio_lt_one :
    1 / ((1 + Real.sqrt 5) / 2) < 1 := by
  have h5 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [div_lt_one (by positivity)]
  linarith

theorem bateman_hopf_latitude_60deg_in_pi :
    (0 : ℝ) < 1.05 ∧ (1.05 : ℝ) < Real.pi := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  constructor <;> linarith

theorem bateman_pi_sq_bracket :
    (9.85 : ℝ) < Real.pi ^ 2 ∧ Real.pi ^ 2 < (9.90 : ℝ) := by
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  constructor <;> nlinarith

end

end UHFT.TrackII
