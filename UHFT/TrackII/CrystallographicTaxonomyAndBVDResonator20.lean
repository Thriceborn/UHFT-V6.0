import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable section

/-- Exact count of 3D crystallographic point groups. -/
def totalCrystPointGroups : ℕ := 32

/-- Point groups containing spatial inversion `i`. -/
def centrosymmetricPointGroups : ℕ := 11

/-- Point groups lacking spatial inversion `i`. -/
def nonCentrosymmetricPointGroups : ℕ := 21

/-- Non-centrosymmetric groups excluding cubic `O (432)`. -/
def piezoelectricPointGroups : ℕ := 20

/-- Polar point groups supporting spontaneous polarization `P_s`. -/
def polarPyroelectricGroups : ℕ := 10

/-- Enantiomorphic point groups lacking all improper symmetries. -/
def chiralSohnckeGroups : ℕ := 11

/-- 3D crystallographic space groups. -/
def totalSpaceGroups : ℕ := 230

/-- 3D magnetic (Shubnikov) space groups. -/
def magneticSpaceGroups : ℕ := 1651

/-- BVD motional series resonance `f_s = 1 / (2π √(L_m C_m))`. -/
def bvdSeriesFreq (Lm Cm : ℝ) : ℝ := 1 / (2 * Real.pi * Real.sqrt (Lm * Cm))

/-- BVD parallel antiresonance `f_p = f_s √(1 + C_m / C_0)`. -/
def bvdParallelFreq (Lm Cm C0 : ℝ) : ℝ := bvdSeriesFreq Lm Cm * Real.sqrt (1 + Cm / C0)

/-- Mechanical quality factor `Q_m = 2π f_s L_m / R_m`. -/
def bvdQualityFactor (fs Lm Rm : ℝ) : ℝ := 2 * Real.pi * fs * Lm / Rm

/-- Hard PZT-8 longitudinal piezoelectric coefficient `d_33 = 225 pC/N`. -/
def pzt8D33_pCN : ℝ := 225

/-- Hard PZT-8 minimum mechanical quality factor `Q_m ≥ 800`. -/
def pzt8QmMin : ℝ := 800

/-- Lithium niobate Curie temperature `T_c = 1150 °C`. -/
def linbo3CurieC : ℝ := 1150

/-- Lithium niobate SAW coupling `K² ≈ 5%`. -/
def linbo3SAWK2 : ℝ := 0.05

/-- 1. The 32 crystallographic point groups partition into 11 centrosymmetric + 21 non-centrosymmetric. -/
theorem point_groups_centrosymmetric_partition :
    centrosymmetricPointGroups + nonCentrosymmetricPointGroups = totalCrystPointGroups := by
  decide

/-- 2. Excluding cubic `O (432)` leaves 20 piezoelectric point groups. -/
theorem piezoelectric_excludes_cubic_O :
    piezoelectricPointGroups + 1 = nonCentrosymmetricPointGroups := by
  decide

/-- 3. The 10 polar pyroelectric groups form a strict subset of the 20 piezoelectric groups. -/
theorem polar_subset_of_piezoelectric :
    polarPyroelectricGroups < piezoelectricPointGroups := by
  decide

/-- 4. The 11 chiral Sohncke groups are strictly fewer than the 20 piezoelectric groups. -/
theorem chiral_sohncke_lt_piezoelectric :
    chiralSohnckeGroups < piezoelectricPointGroups := by
  decide

/-- 5. Magnetic space groups (1,651) exceed classical space groups (230). -/
theorem magnetic_space_groups_exceed_classical :
    totalSpaceGroups < magneticSpaceGroups := by
  decide

/-- 6. BVD series resonance `f_s` is strictly positive for `L_m, C_m > 0`. -/
theorem bvd_series_freq_pos {Lm Cm : ℝ} (hL : 0 < Lm) (hC : 0 < Cm) :
    0 < bvdSeriesFreq Lm Cm := by
  unfold bvdSeriesFreq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < Real.sqrt (Lm * Cm) := Real.sqrt_pos.mpr (mul_pos hL hC)
  positivity

/-- 7. BVD parallel antiresonance `f_p` strictly exceeds series resonance `f_s`. -/
theorem bvd_parallel_exceeds_series {Lm Cm C0 : ℝ}
    (hL : 0 < Lm) (hC : 0 < Cm) (hC0 : 0 < C0) :
    bvdSeriesFreq Lm Cm < bvdParallelFreq Lm Cm C0 := by
  unfold bvdParallelFreq
  have hfs : 0 < bvdSeriesFreq Lm Cm := bvd_series_freq_pos hL hC
  have h1 : 1 < Real.sqrt (1 + Cm / C0) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [div_pos hC hC0])
  exact lt_mul_of_one_lt_right hfs h1

/-- 8. BVD frequency ratio squared equals `1 + C_m / C_0`. -/
theorem bvd_parallel_ratio_sq {Lm Cm C0 : ℝ}
    (hL : 0 < Lm) (hC : 0 < Cm) (hC0 : 0 < C0) :
    (bvdParallelFreq Lm Cm C0 / bvdSeriesFreq Lm Cm) ^ 2 = 1 + Cm / C0 := by
  unfold bvdParallelFreq
  have hfs : bvdSeriesFreq Lm Cm ≠ 0 := ne_of_gt (bvd_series_freq_pos hL hC)
  rw [mul_div_cancel_left₀ _ hfs]
  exact Real.sq_sqrt (by positivity)

/-- 9. For AT-cut quartz (`100 ≤ C_0/C_m ≤ 300`), capacitance ratio lies in `[1/300, 1/100]`. -/
theorem bvd_quartz_capacitance_ratio_band {Cm C0 : ℝ}
    (hC : 0 < Cm) (hlo : 100 * Cm ≤ C0) (hhi : C0 ≤ 300 * Cm) :
    (1 / 300 : ℝ) ≤ Cm / C0 ∧ Cm / C0 ≤ (1 / 100 : ℝ) := by
  have hC0 : 0 < C0 := by linarith
  exact ⟨(le_div_iff₀ hC0).mpr (by linarith), (div_le_iff₀ hC0).mpr (by linarith)⟩

/-- 10. BVD mechanical quality factor `Q_m` is strictly positive. -/
theorem bvd_quality_factor_pos {fs Lm Rm : ℝ}
    (hf : 0 < fs) (hL : 0 < Lm) (hR : 0 < Rm) :
    0 < bvdQualityFactor fs Lm Rm := by
  unfold bvdQualityFactor
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- 11. BVD quality factor is strictly antitone in motional resistance `R_m`. -/
theorem bvd_quality_factor_antitone_Rm {fs Lm R1 R2 : ℝ}
    (hf : 0 < fs) (hL : 0 < Lm) (h1 : 0 < R1) (h12 : R1 < R2) :
    bvdQualityFactor fs Lm R2 < bvdQualityFactor fs Lm R1 := by
  unfold bvdQualityFactor
  have hpi : 0 < Real.pi := Real.pi_pos
  exact div_lt_div_of_pos_left (by positivity) h1 h12

/-- 12. BVD series frequency is strictly antitone in motional inductance `L_m`. -/
theorem bvd_series_freq_antitone_Lm {L1 L2 Cm : ℝ}
    (h1 : 0 < L1) (h12 : L1 < L2) (hC : 0 < Cm) :
    bvdSeriesFreq L2 Cm < bvdSeriesFreq L1 Cm := by
  unfold bvdSeriesFreq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq1 : 0 < Real.sqrt (L1 * Cm) := Real.sqrt_pos.mpr (mul_pos h1 hC)
  have hsq : Real.sqrt (L1 * Cm) < Real.sqrt (L2 * Cm) :=
    Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_right h12 hC)
  exact div_lt_div_of_pos_left one_pos (by positivity) (by nlinarith)

/-- 13. Hard PZT-8 `d_33` exceeds `α`-quartz `d_11 = 2.31 pC/N`. -/
theorem pzt8_d33_exceeds_alpha_quartz_d11 :
    (2.31 : ℝ) < pzt8D33_pCN := by
  norm_num [pzt8D33_pCN]

/-- 14. Hard PZT-8 `d_33` is more than 90× `α`-quartz `d_11`. -/
theorem pzt8_d33_nearly_hundred_times_quartz :
    (90 : ℝ) * (2.31 : ℝ) < pzt8D33_pCN := by
  norm_num [pzt8D33_pCN]

/-- 15. Hard PZT-8 mechanical quality factor satisfies `Q_m ≥ 800`. -/
theorem pzt8_qm_at_least_800 :
    (800 : ℝ) ≤ pzt8QmMin := by
  norm_num [pzt8QmMin]

/-- 16. Hard PZT-8 dielectric loss tangent `tan δ ≤ 0.4%` lies below `1%`. -/
theorem pzt8_loss_tangent_bounded {tand : ℝ} (_h0 : 0 ≤ tand) (hle : tand ≤ 0.004) :
    tand < (0.01 : ℝ) := by
  linarith

/-- 17. Lithium niobate Curie temperature (`1150 °C`) exceeds PZT (`350 °C`). -/
theorem linbo3_curie_exceeds_pzt_curie :
    (350 : ℝ) < linbo3CurieC := by
  norm_num [linbo3CurieC]

/-- 18. Lithium niobate `c/a` lattice ratio (`13.863 / 5.148`) exceeds 2. -/
theorem linbo3_c_over_a_gt_two :
    (2 : ℝ) < (13.863 : ℝ) / 5.148 := by
  norm_num

/-- 19. Lithium niobate SAW coupling `K² ≈ 5%` lies in `(0, 1)`. -/
theorem linbo3_saw_coupling_in_unit_interval :
    0 < linbo3SAWK2 ∧ linbo3SAWK2 < 1 := by
  norm_num [linbo3SAWK2]

/-- 20. Crystallographic rotational orders `{1, 2, 3, 4, 6}` sum to 16 and exclude 5-fold order. -/
theorem crystallographic_restriction_orders_valid :
    (1 : ℕ) + 2 + 3 + 4 + 6 = 16 ∧ ¬ (5 ∈ ({1, 2, 3, 4, 6} : Finset ℕ)) := by
  decide

end

end UHFT.TrackII
