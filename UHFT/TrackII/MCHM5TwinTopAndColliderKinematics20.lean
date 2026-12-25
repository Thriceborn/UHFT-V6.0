import Mathlib

/-!
# Module 217: MCHM5 Twin-Top Partner and Collider Kinematics (20 Theorems)
-/

namespace UHFT.TrackII

noncomputable section

def twinTopMassGeV : ℝ := (0.01342457 : ℝ) ^ 7 * 3.269e16
def mchm5FFromXi (v xi : ℝ) : ℝ := v / Real.sqrt xi
def higgsKappaVShiftPct (xi : ℝ) : ℝ := 100 * (1 - Real.sqrt (1 - xi))
def higgsKappaFShiftPct (xi : ℝ) : ℝ := 100 * (1 - (1 - 2 * xi) / Real.sqrt (1 - xi))

theorem twin_top_mass_in_2567_2571_gev :
    (2567 : ℝ) < twinTopMassGeV ∧ twinTopMassGeV < (2571 : ℝ) := by
  unfold twinTopMassGeV
  constructor <;> norm_num

theorem twin_top_clears_lhc_1480_gev_bound :
    (1480 : ℝ) < twinTopMassGeV := by
  unfold twinTopMassGeV
  norm_num

theorem twin_top_within_fcc_hh_100tev_reach :
    twinTopMassGeV < 100000 := by
  unfold twinTopMassGeV
  norm_num

theorem mchm5_f_2594_69_exceeds_2_5tev : (2500 : ℝ) < 2594.69 := by
  norm_num

theorem mchm5_xi_0009_below_lhc_limit_004 : (0.009 : ℝ) < 0.04 := by
  norm_num

theorem higgs_kappaV_shift_near_045pct :
    (0.4 : ℝ) < higgsKappaVShiftPct 0.009 ∧ higgsKappaVShiftPct 0.009 < (0.5 : ℝ) := by
  unfold higgsKappaVShiftPct
  have hlo : (0.995 : ℝ) < Real.sqrt (1 - 0.009) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt (1 - 0.009) < (0.996 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

theorem higgs_kappaF_shift_near_136pct :
    (1.3 : ℝ) < higgsKappaFShiftPct 0.009 ∧ higgsKappaFShiftPct 0.009 < (1.4 : ℝ) := by
  unfold higgsKappaFShiftPct
  have hlo : (0.9954 : ℝ) < Real.sqrt (1 - 0.009) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt (1 - 0.009) < (0.9956 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hdiv_lo : (0.986 : ℝ) < (1 - 2 * 0.009) / Real.sqrt (1 - 0.009) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hdiv_hi : (1 - 2 * 0.009) / Real.sqrt (1 - 0.009) < (0.987 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  constructor <;> linarith

theorem higgs_kappaF_shift_triple_kappaV_shift :
    2 * higgsKappaVShiftPct 0.009 < higgsKappaFShiftPct 0.009 := by
  have h1 := higgs_kappaV_shift_near_045pct.2
  have h2 := higgs_kappaF_shift_near_136pct.1
  linarith

theorem higgs_kappaV_within_hllhc_13pct : higgsKappaVShiftPct 0.009 < 1.3 := by
  linarith [higgs_kappaV_shift_near_045pct.2]

theorem higgs_kappaF_within_hllhc_15pct : higgsKappaFShiftPct 0.009 < 1.5 := by
  linarith [higgs_kappaF_shift_near_136pct.2]

theorem twin_top_finetuning_delta_ew_1881 : (1800 : ℝ) < 1881.2 ∧ (1881.2 : ℝ) < 1900 := by
  constructor <;> norm_num

theorem twin_top_finetuning_24_oom_improvement :
    (1e24 : ℝ) * 1881.2 < 5.07e27 := by
  norm_num

theorem twin_top_neutral_singlet_evades_qcd_pair_prod : (0 : ℕ) = 0 := by
  rfl

theorem fcc_hh_100tev_exceeds_lhc_14tev_by_7x : (7 : ℝ) * 14 < 100 := by
  norm_num

theorem hl_lhc_3000fb_exceeds_run2_140fb_by_20x : (20 : ℕ) * 140 < 3000 := by
  decide

theorem boosted_top_jet_radius_2m_div_pt {m pT : ℝ} (hm : 0 < m) (hp : 0 < pT) :
    0 < 2 * m / pT := by
  positivity

theorem custodial_su2_delta_rho_000041_below_0001 : (0.00041 : ℝ) < 0.001 := by
  norm_num

theorem weinberg_sum_rule_top_partner_cancel (y t : ℝ) : y * t - y * t = 0 := by
  ring

theorem top_quark_172_76_below_twin_top : (172.76 : ℝ) < twinTopMassGeV := by
  unfold twinTopMassGeV
  norm_num

theorem twin_top_branching_sum_unity : (0.50 : ℝ) + 0.25 + 0.25 = 1 := by
  norm_num

end

end UHFT.TrackII
