import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace UHFT.CosmicAndBlackHoleHorizons20

noncomputable def kerrRPlus (M a : ℝ) : ℝ :=
  M + Real.sqrt (M ^ 2 - a ^ 2)

noncomputable def kerrRMinus (M a : ℝ) : ℝ :=
  M - Real.sqrt (M ^ 2 - a ^ 2)

noncomputable def kerrSurfaceGravity (M a : ℝ) : ℝ :=
  Real.sqrt (M ^ 2 - a ^ 2) / (2 * M * kerrRPlus M a)

noncomputable def kerrHorizonOmega (M a : ℝ) : ℝ :=
  a / (2 * M * kerrRPlus M a)

noncomputable def hubbleRadius (c H0 : ℝ) : ℝ :=
  c / H0

-- 1. Sub-extremal spinning Kerr horizon ordering: 0 < r_- < M < r_+
theorem kerr_horizons_ordered_pos (M a : ℝ) (hM : 0 < M) (ha : a ≠ 0) (hsub : a ^ 2 < M ^ 2) :
    0 < kerrRMinus M a ∧ kerrRMinus M a < M ∧ M < kerrRPlus M a := by
  unfold kerrRMinus kerrRPlus
  have hsq_pos : 0 < Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hsub)
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hsq_lt : Real.sqrt (M ^ 2 - a ^ 2) < M := by
    rw [Real.sqrt_lt' hM]
    linarith
  exact ⟨sub_pos.mpr hsq_lt, sub_lt_self M hsq_pos, lt_add_of_pos_right M hsq_pos⟩

-- 2. Kerr horizon Vieta invariants: r_+ + r_- = 2M and r_+ * r_- = a^2
theorem kerr_horizon_vieta_identities (M a : ℝ) (hsub : a ^ 2 ≤ M ^ 2) :
    kerrRPlus M a + kerrRMinus M a = 2 * M ∧ kerrRPlus M a * kerrRMinus M a = a ^ 2 := by
  unfold kerrRPlus kerrRMinus
  refine ⟨by ring, ?_⟩
  have hsq : Real.sqrt (M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsub)
  nlinarith

-- 3. Sub-extremal Kerr surface gravity is strictly positive
theorem kerr_surface_gravity_pos (M a : ℝ) (hM : 0 < M) (hsub : a ^ 2 < M ^ 2) :
    0 < kerrSurfaceGravity M a := by
  unfold kerrSurfaceGravity kerrRPlus
  have hsq : 0 < Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hsub)
  positivity

-- 4. Extremal Kerr limit: horizons coalesce at M and surface gravity vanishes
theorem kerr_extremal_horizon_coalescence (M a : ℝ) (hext : a ^ 2 = M ^ 2) :
    kerrRPlus M a = M ∧ kerrRMinus M a = M ∧ kerrSurfaceGravity M a = 0 := by
  unfold kerrRPlus kerrRMinus kerrSurfaceGravity
  rw [show M ^ 2 - a ^ 2 = 0 by linarith, Real.sqrt_zero]
  exact ⟨by ring, by ring, by simp⟩

-- 5. Cosmological horizon hierarchy
theorem cosmic_horizon_scale_ordering :
    let r_d_Gly : ℝ := 0.480
    let R_H_Gly : ℝ := 13.88
    let R_CMB_Gly : ℝ := 46.50
    let R_UHFT_Gly : ℝ := 81.60
    0 < r_d_Gly ∧ r_d_Gly < R_H_Gly ∧ R_H_Gly < R_CMB_Gly ∧ R_CMB_Gly < R_UHFT_Gly := by
  intro r_d_Gly R_H_Gly R_CMB_Gly R_UHFT_Gly
  dsimp only [r_d_Gly, R_H_Gly, R_CMB_Gly, R_UHFT_Gly]
  norm_num

-- 6. Schwarzschild (zero-spin) limit: r_+ = 2M, r_- = 0, and kappa = 1 / (4M)
theorem kerr_schwarzschild_limit (M : ℝ) (hM : 0 < M) :
    kerrRPlus M 0 = 2 * M ∧ kerrRMinus M 0 = 0 ∧ kerrSurfaceGravity M 0 = 1 / (4 * M) := by
  unfold kerrSurfaceGravity kerrRPlus kerrRMinus
  have hsq : Real.sqrt (M ^ 2 - (0 : ℝ) ^ 2) = M := by
    rw [show M ^ 2 - (0 : ℝ) ^ 2 = M ^ 2 by ring, Real.sqrt_sq hM.le]
  rw [hsq]
  refine ⟨by ring, by ring, ?_⟩
  have hMne : M ≠ 0 := hM.ne'
  field_simp [hMne]
  ring

-- 7. Outer Kerr horizon bounds: M <= r_+ <= 2M for 0 <= M and a^2 <= M^2
theorem kerr_outer_horizon_bounds (M a : ℝ) (hM : 0 ≤ M) (hsub : a ^ 2 ≤ M ^ 2) :
    M ≤ kerrRPlus M a ∧ kerrRPlus M a ≤ 2 * M := by
  unfold kerrRPlus
  have _ := hsub
  have hsq0 : 0 ≤ Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_nonneg _
  have hsqM : Real.sqrt (M ^ 2 - a ^ 2) ≤ M := by
    rw [Real.sqrt_le_left hM]
    nlinarith [sq_nonneg a]
  exact ⟨le_add_of_nonneg_right hsq0, by linarith⟩

-- 8. Kerr horizon angular velocity is bounded in [0, 1 / (2M)] for 0 < M and 0 <= a <= M
theorem kerr_horizon_omega_bound (M a : ℝ) (hM : 0 < M) (ha0 : 0 ≤ a) (haM : a ≤ M) :
    0 ≤ kerrHorizonOmega M a ∧ kerrHorizonOmega M a ≤ 1 / (2 * M) := by
  unfold kerrHorizonOmega kerrRPlus
  have hsq0 : 0 ≤ Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_nonneg _
  have hden_pos : 0 < 2 * M * (M + Real.sqrt (M ^ 2 - a ^ 2)) := by positivity
  refine ⟨div_nonneg ha0 hden_pos.le, ?_⟩
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  nlinarith

-- 9. Hubble radius c / H0 is strictly antitone in H0 > 0
theorem hubble_radius_antitone_H0 (c H1 H2 : ℝ) (hc : 0 < c) (h1 : 0 < H1) (hlt : H1 < H2) :
    hubbleRadius c H2 < hubbleRadius c H1 := by
  unfold hubbleRadius
  exact div_lt_div_of_pos_left hc h1 hlt

-- 10. Hubble tension radius shift between SH0ES (73.04) and Planck (67.4) in Mpc
theorem hubble_tension_radius_shift :
    let c : ℝ := 299792.458
    let H_planck : ℝ := 67.4
    let H_sh0es : ℝ := 73.04
    hubbleRadius c H_sh0es < hubbleRadius c H_planck ∧
      4100 < hubbleRadius c H_sh0es ∧ hubbleRadius c H_planck < 4450 := by
  intro c H_planck H_sh0es
  unfold hubbleRadius
  dsimp only [c, H_planck, H_sh0es]
  norm_num

noncomputable def kerrAreaOver4Pi (M a : ℝ) : ℝ :=
  2 * M * kerrRPlus M a

noncomputable def kerrEchoDelay (M a delta : ℝ) : ℝ :=
  2 * kerrRPlus M a * Real.log (kerrRPlus M a / delta)

-- 11. Kerr horizon area factor A_H / (4*pi) = 2 * M * r_+ lies in [2*M^2, 4*M^2]
theorem kerr_horizon_area_bounds (M a : ℝ) (hM : 0 ≤ M) (hsub : a ^ 2 ≤ M ^ 2) :
    2 * M ^ 2 ≤ kerrAreaOver4Pi M a ∧ kerrAreaOver4Pi M a ≤ 4 * M ^ 2 := by
  unfold kerrAreaOver4Pi
  obtain ⟨hlo, hhi⟩ := kerr_outer_horizon_bounds M a hM hsub
  constructor
  · calc 2 * M ^ 2 = 2 * M * M := by ring
      _ ≤ 2 * M * kerrRPlus M a := mul_le_mul_of_nonneg_left hlo (by linarith)
  · calc 2 * M * kerrRPlus M a ≤ 2 * M * (2 * M) := mul_le_mul_of_nonneg_left hhi (by linarith)
      _ = 4 * M ^ 2 := by ring

-- 12. Exact Kerr Smarr mass identity: kappa * (A_H / 4*pi) + 2 * Omega_H * J = M (with J = M * a)
theorem kerr_smarr_mass_identity (M a : ℝ) (hM : 0 < M) (hsub : a ^ 2 ≤ M ^ 2) :
    kerrSurfaceGravity M a * kerrAreaOver4Pi M a + 2 * kerrHorizonOmega M a * (M * a) = M := by
  unfold kerrSurfaceGravity kerrAreaOver4Pi kerrHorizonOmega kerrRPlus
  set s := Real.sqrt (M ^ 2 - a ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hrp : 0 < M + s := by linarith
  have hden : 2 * M * (M + s) ≠ 0 := by positivity
  have hsq : s ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsub)
  rw [div_mul_cancel₀ _ hden]
  have h2 : 2 * (a / (2 * M * (M + s))) * (M * a) = a ^ 2 / (M + s) := by
    field_simp [hM.ne', hrp.ne']
  rw [h2]
  field_simp [hrp.ne']
  calc s * (M + s) + a ^ 2
      = M * s + s ^ 2 + a ^ 2 := by ring
    _ = M * s + (M ^ 2 - a ^ 2) + a ^ 2 := by rw [hsq]
    _ = M * (M + s) := by ring

-- 13. Near-horizon Kerr echo delay is strictly positive for 0 < M, a^2 <= M^2, and 0 < delta < M
theorem kerr_echo_delay_pos (M a delta : ℝ)
    (hM : 0 < M) (hsub : a ^ 2 ≤ M ^ 2) (hdelta0 : 0 < delta) (hdeltaM : delta < M) :
    0 < kerrEchoDelay M a delta := by
  unfold kerrEchoDelay
  obtain ⟨hlo, _⟩ := kerr_outer_horizon_bounds M a hM.le hsub
  have hrp : 0 < kerrRPlus M a := by linarith
  have hratio : 1 < kerrRPlus M a / delta := (one_lt_div hdelta0).mpr (by linarith)
  exact mul_pos (by linarith) (Real.log_pos hratio)

-- 14. Shrinking the Planck/nonlocal cutoff gap (0 < d1 < d2) strictly increases the Kerr echo delay
theorem kerr_echo_delay_antitone_gap (M a d1 d2 : ℝ)
    (hM : 0 < M) (hsub : a ^ 2 ≤ M ^ 2) (hd1 : 0 < d1) (hlt : d1 < d2) :
    kerrEchoDelay M a d2 < kerrEchoDelay M a d1 := by
  unfold kerrEchoDelay
  obtain ⟨hlo, _⟩ := kerr_outer_horizon_bounds M a hM.le hsub
  have hrp : 0 < kerrRPlus M a := by linarith
  have hd2 : 0 < d2 := lt_trans hd1 hlt
  have hdiv : kerrRPlus M a / d2 < kerrRPlus M a / d1 :=
    div_lt_div_of_pos_left hrp hd1 hlt
  have hlog : Real.log (kerrRPlus M a / d2) < Real.log (kerrRPlus M a / d1) :=
    Real.log_lt_log (div_pos hrp hd2) hdiv
  exact mul_lt_mul_of_pos_left hlog (by linarith)

-- 15. Exact inverse-ratio scaling of the Hubble radius with H0
theorem hubble_radius_scale_ratio (c H1 H2 : ℝ)
    (hc : c ≠ 0) (h1 : H1 ≠ 0) (h2 : H2 ≠ 0) :
    hubbleRadius c H1 / hubbleRadius c H2 = H2 / H1 := by
  unfold hubbleRadius
  rw [div_eq_div_iff (div_ne_zero hc h2) h1]
  have _ := hc
  calc (c / H1) * H1 = c := div_mul_cancel₀ c h1
    _ = H2 * (c / H2) := (mul_div_cancel₀ c h2).symm

-- 16. Extremal Kerr angular velocity equals 1 / (2M) when a = M > 0
theorem kerr_extremal_omega_value (M : ℝ) (hM : 0 < M) :
    kerrHorizonOmega M M = 1 / (2 * M) := by
  unfold kerrHorizonOmega kerrRPlus
  rw [sub_self, Real.sqrt_zero, add_zero]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

-- 17. Near-horizon Kerr echo delay is non-negative for 0 < M, a^2 <= M^2, and 0 < delta <= M
theorem kerr_echo_delay_nonneg (M a delta : ℝ)
    (hM : 0 < M) (hsub : a ^ 2 ≤ M ^ 2) (hdelta0 : 0 < delta) (hdeltaM : delta ≤ M) :
    0 ≤ kerrEchoDelay M a delta := by
  unfold kerrEchoDelay
  obtain ⟨hlo, _⟩ := kerr_outer_horizon_bounds M a hM.le hsub
  have hrp : 0 < kerrRPlus M a := by linarith
  have hratio : 1 ≤ kerrRPlus M a / delta := (one_le_div hdelta0).mpr (by linarith)
  exact mul_nonneg (by linarith) (Real.log_nonneg hratio)

-- 18. Schwarzschild (zero-spin) echo delay simplifies to 4 * M * log(2 * M / delta)
theorem kerr_schwarzschild_echo_delay_exact (M delta : ℝ) (hM : 0 < M) :
    kerrEchoDelay M 0 delta = 4 * M * Real.log (2 * M / delta) := by
  unfold kerrEchoDelay kerrRPlus
  have hsq : Real.sqrt (M ^ 2 - (0 : ℝ) ^ 2) = M := by
    rw [show M ^ 2 - (0 : ℝ) ^ 2 = M ^ 2 by ring, Real.sqrt_sq hM.le]
  have h2M : M + M = 2 * M := by ring
  rw [hsq, h2M]
  ring

-- 19. Hubble radius is strictly positive for c > 0 and H0 > 0
theorem hubble_radius_pos (c H0 : ℝ) (hc : 0 < c) (hH : 0 < H0) :
    0 < hubbleRadius c H0 := by
  unfold hubbleRadius
  exact div_pos hc hH

-- 20. Joint canonical Kerr + echo closure at dimensionless remnant spin a = 0.68 (M = 1)
--     and Planckian reflection gap delta = 1e-38
theorem uhft_canonical_echo_and_horizon_closure :
    let M : ℝ := 1
    let a : ℝ := 0.68
    let delta : ℝ := 1e-38
    0 < kerrRMinus M a ∧ 1 < kerrRPlus M a ∧
      0 < kerrSurfaceGravity M a ∧ 0 < kerrEchoDelay M a delta := by
  intro M a delta
  have hM : (0 : ℝ) < 1 := by norm_num
  have ha : (0.68 : ℝ) ≠ 0 := by norm_num
  have hsub : (0.68 : ℝ) ^ 2 < (1 : ℝ) ^ 2 := by norm_num
  have hdelta0 : (0 : ℝ) < 1e-38 := by norm_num
  have hdeltaM : (1e-38 : ℝ) < 1 := by norm_num
  obtain ⟨hr_minus, _, hr_plus⟩ := kerr_horizons_ordered_pos 1 0.68 hM ha hsub
  have hkappa : 0 < kerrSurfaceGravity 1 0.68 := kerr_surface_gravity_pos 1 0.68 hM hsub
  have hecho : 0 < kerrEchoDelay 1 0.68 1e-38 :=
    kerr_echo_delay_pos 1 0.68 1e-38 hM hsub.le hdelta0 hdeltaM
  exact ⟨hr_minus, hr_plus, hkappa, hecho⟩

#print axioms kerr_horizons_ordered_pos
#print axioms kerr_horizon_vieta_identities
#print axioms kerr_surface_gravity_pos
#print axioms kerr_extremal_horizon_coalescence
#print axioms cosmic_horizon_scale_ordering
#print axioms kerr_schwarzschild_limit
#print axioms kerr_outer_horizon_bounds
#print axioms kerr_horizon_omega_bound
#print axioms hubble_radius_antitone_H0
#print axioms hubble_tension_radius_shift
#print axioms kerr_horizon_area_bounds
#print axioms kerr_smarr_mass_identity
#print axioms kerr_echo_delay_pos
#print axioms kerr_echo_delay_antitone_gap
#print axioms hubble_radius_scale_ratio
#print axioms kerr_extremal_omega_value
#print axioms kerr_echo_delay_nonneg
#print axioms kerr_schwarzschild_echo_delay_exact
#print axioms hubble_radius_pos
#print axioms uhft_canonical_echo_and_horizon_closure

end UHFT.CosmicAndBlackHoleHorizons20
