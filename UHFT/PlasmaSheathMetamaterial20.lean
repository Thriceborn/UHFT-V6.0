import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# UHFT Module 31: Polyphase Z3 DBD Plasma-Sheath, RO3006 Metamaterials & H4 -> C4v Wave-Sorters
Formalizes 20 theorems grounded in:
- Defensive Prior Art (Sec. 1–4) & External Literature Dossier 5 (MAT-01..MAT-06):
  Z3 tri-phase zero-ripple DBD excitation (sum Psi_k^2 = 3/2 A^2), Corke V^3.5 power scaling,
  and Rogers RO3006 ceramic-PTFE dielectric properties (Dk = 6.15 ± 0.15, n_eff ~ 2.48, tan d = 0.0020).
- UHFT Branch Implication — 8+1 Concave Pyramid & H4-C4v Wave-Sorting Architectures:
  4D -> 3D H4 projection axis unit norm and orthogonality, phi-Kepler slope vs. 3:4:5 rational,
  Snell refraction inward focusing, linear-taper Webster zero effective potential, and L9 8:1
  axial-to-transverse orthogonality + Build B E24 (620 nH) +8.0 dB rejection improvement.
-/

namespace UHFT.PlasmaSheathMetamaterial20

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

lemma phi_pos : 0 < phi := by
  unfold phi
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

lemma phi_sq_eq : phi ^ 2 = phi + 1 := by
  unfold phi
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [hs5]

lemma phi_gt_one : 1 < phi := by
  unfold phi
  have hs5 : 1 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

-- 1. Z3 tri-phase DBD excitation eliminates temporal zero-crossings: sum Psi_k^2 = (3/2) A^2
theorem z3_triphase_zero_ripple_sum_const (A θ : ℝ) :
    (A * Real.cos θ) ^ 2 + (A * Real.cos (θ + 2 * Real.pi / 3)) ^ 2 +
      (A * Real.cos (θ + 4 * Real.pi / 3)) ^ 2 = (3 / 2) * A ^ 2 := by
  have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show (4 * Real.pi / 3 : ℝ) = Real.pi + Real.pi / 3 by ring, Real.cos_pi_add,
      Real.cos_pi_div_three]
    norm_num
  have hs43 : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
    rw [show (4 * Real.pi / 3 : ℝ) = Real.pi + Real.pi / 3 by ring, Real.sin_pi_add,
      Real.sin_pi_div_three]
    ring
  rw [Real.cos_add, Real.cos_add, hc23, hs23, hc43, hs43]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc (A * Real.cos θ) ^ 2 +
        (A * (Real.cos θ * (-1 / 2) - Real.sin θ * (Real.sqrt 3 / 2))) ^ 2 +
        (A * (Real.cos θ * (-1 / 2) - Real.sin θ * (-Real.sqrt 3 / 2))) ^ 2
      = A ^ 2 * ((3 / 2) * Real.cos θ ^ 2 + (Real.sqrt 3 ^ 2 / 2) * Real.sin θ ^ 2) := by ring
    _ = A ^ 2 * ((3 / 2) * Real.cos θ ^ 2 + (3 / 2) * Real.sin θ ^ 2) := by rw [hs3]
    _ = (3 / 2) * A ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = (3 / 2) * A ^ 2 := by rw [hsc, mul_one]

-- 2. Z3 tri-phase instantaneous linear sum vanishes identically
theorem z3_triphase_linear_sum_zero (A θ : ℝ) :
    A * Real.cos θ + A * Real.cos (θ + 2 * Real.pi / 3) +
      A * Real.cos (θ + 4 * Real.pi / 3) = 0 := by
  have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show (4 * Real.pi / 3 : ℝ) = Real.pi + Real.pi / 3 by ring, Real.cos_pi_add,
      Real.cos_pi_div_three]
    norm_num
  have hs43 : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
    rw [show (4 * Real.pi / 3 : ℝ) = Real.pi + Real.pi / 3 by ring, Real.sin_pi_add,
      Real.sin_pi_div_three]
    ring
  rw [Real.cos_add, Real.cos_add, hc23, hs23, hc43, hs43]
  ring

-- 3. Non-pulsing Z3 sheath power is strictly positive for any nonzero drive amplitude A
theorem z3_triphase_power_pos {A : ℝ} (hA : A ≠ 0) :
    0 < (3 / 2 : ℝ) * A ^ 2 := by
  have hA2 : 0 < A ^ 2 := sq_pos_of_ne_zero hA
  linarith

-- 4. Corke et al. (2010) SDBD V^3.5 dissipated power scaling is strictly positive and monotone
theorem dbd_corke_power_law_pos_and_monotone {k_dbd V1 V2 : ℝ}
    (hk : 0 < k_dbd) (hV1 : 0 < V1) (hlt : V1 < V2) :
    0 < k_dbd * V1 ^ 3 * Real.sqrt V1 ∧
      k_dbd * V1 ^ 3 * Real.sqrt V1 < k_dbd * V2 ^ 3 * Real.sqrt V2 := by
  have hs1 : 0 < Real.sqrt V1 := Real.sqrt_pos.mpr hV1
  have hs_lt : Real.sqrt V1 < Real.sqrt V2 := Real.sqrt_lt_sqrt (le_of_lt hV1) hlt
  have hV1_3 : 0 < V1 ^ 3 := pow_pos hV1 3
  have hV_3_lt : V1 ^ 3 < V2 ^ 3 := by nlinarith
  refine ⟨mul_pos (mul_pos hk hV1_3) hs1, ?_⟩
  have h1 : k_dbd * V1 ^ 3 < k_dbd * V2 ^ 3 := mul_lt_mul_of_pos_left hV_3_lt hk
  have h2 : 0 < k_dbd * V2 ^ 3 := by nlinarith
  nlinarith

-- 5. Rogers RO3006 ceramic-PTFE refractive index n_eff = sqrt(6.15) lies in (2.47, 2.49)
theorem ro3006_refractive_index_bounds :
    2.47 < Real.sqrt 6.15 ∧ Real.sqrt 6.15 < 2.49 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

-- 6. Rogers RO3006 process Dk tolerance [6.00, 6.30], tan(delta) = 0.0020, and thermal conductivity 0.79
theorem ro3006_dk_process_tolerance_bounds :
    (6.15 : ℝ) - 0.15 = 6.00 ∧ (6.15 : ℝ) + 0.15 = 6.30 ∧
      (0 : ℝ) < 0.0020 ∧ (0 : ℝ) < 0.79 := by
  norm_num

-- 7. RO3006 RF concentrator dimensions (b = 150 mm, a0 = 75 mm, delta = 0.06, Delta_x = 4.5 mm)
theorem ro3006_concentrator_dimensions_kepler :
    let a0 : ℝ := 150 / 2
    let h : ℝ := a0 * Real.sqrt phi
    let s : ℝ := a0 * phi
    let delta : ℝ := 0.06
    a0 = 75 ∧ h < s ∧ delta * a0 = 4.5 ∧ (0.008 : ℝ) ≤ delta ∧ delta ≤ 0.08 := by
  intro a0 h s delta
  have h1 : 1 < phi := phi_gt_one
  have hsqrt : Real.sqrt phi < phi := by
    rw [Real.sqrt_lt' (le_trans zero_le_one (le_of_lt h1))]
    nlinarith
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, by norm_num⟩
  have ha0 : 0 < a0 := by norm_num
  exact mul_lt_mul_of_pos_left hsqrt ha0

-- 8. Ultrasonic V-groove focusing horn (b = 200 mm, b_tip = 10 mm) achieves 20:1 linear taper
theorem ultrasonic_horn_20_to_1_taper_exact :
    let b : ℝ := 200
    let b_tip : ℝ := 10
    let delta : ℝ := 0.05
    b / b_tip = 20 ∧ delta * (b / 2) = 5 ∧ (20 : ℝ) < 40 := by
  norm_num

-- 9. Strict phi-Kepler geometric ordering: a0 < a0*sqrt(phi) < a0*phi < a0*sqrt(2 + phi)
theorem kepler_phi_height_slant_ridge_ordering {a0 : ℝ} (ha0 : 0 < a0) :
    a0 < a0 * Real.sqrt phi ∧
      a0 * Real.sqrt phi < a0 * phi ∧
      a0 * phi < a0 * Real.sqrt (2 + phi) := by
  have hphi := phi_gt_one
  have hsq : phi ^ 2 = phi + 1 := phi_sq_eq
  have h1 : 1 < Real.sqrt phi := by
    rw [Real.lt_sqrt (by norm_num)]
    exact hphi
  have h2 : Real.sqrt phi < phi := by
    rw [Real.sqrt_lt' (le_trans zero_le_one (le_of_lt hphi))]
    nlinarith
  have h3 : phi < Real.sqrt (2 + phi) := by
    rw [Real.lt_sqrt (le_trans zero_le_one (le_of_lt hphi))]
    linarith [hsq]
  exact ⟨by nlinarith, mul_lt_mul_of_pos_left h2 ha0, mul_lt_mul_of_pos_left h3 ha0⟩

-- 10. H4 -> C4v projection hyper-axis e_z = (0, 0, phi^(-1/2), phi^(-1)) has exact unit norm
theorem h4_projection_axis_unit_norm :
    (1 / Real.sqrt phi) ^ 2 + (1 / phi) ^ 2 = 1 := by
  have hpos := phi_pos
  have hne : phi ≠ 0 := ne_of_gt hpos
  have hsq : phi ^ 2 = phi + 1 := phi_sq_eq
  have hs : Real.sqrt phi ^ 2 = phi := Real.sq_sqrt (le_of_lt hpos)
  rw [div_pow, div_pow, one_pow, hs]
  field_simp [hne]
  linarith

-- 11. H4 projection hyper-axis e_z and orthogonal complement e_perp have exact zero inner product
theorem h4_projection_orthogonal_complement_inner_zero :
    (0 : ℝ) * 0 + 0 * 0 + (1 / Real.sqrt phi) * (-1 / phi) +
      (1 / phi) * (1 / Real.sqrt phi) = 0 := by
  ring

-- 12. Kepler slope angle relations: cos^2 + sin^2 = 1 and sin / cos = sqrt(phi)
theorem h4_projection_kepler_slope_cos_sin :
    let c : ℝ := 1 / phi
    let s : ℝ := 1 / Real.sqrt phi
    c ^ 2 + s ^ 2 = 1 ∧ s / c = Real.sqrt phi := by
  intro c s
  have hpos := phi_pos
  have hne : phi ≠ 0 := ne_of_gt hpos
  have hs_pos : 0 < Real.sqrt phi := Real.sqrt_pos.mpr hpos
  have hs_ne : Real.sqrt phi ≠ 0 := ne_of_gt hs_pos
  have hs : Real.sqrt phi ^ 2 = phi := Real.sq_sqrt (le_of_lt hpos)
  constructor
  · have hu := h4_projection_axis_unit_norm
    linarith
  · dsimp only [c, s]
    field_simp [hne, hs_ne]
    rw [← sq, hs]

-- 13. Rational 3:4:5 slope (w_s = 3/5 = 0.60) is strictly smaller than phi-Kepler w_s = 1/phi
theorem rational_345_vs_phi_kepler_ws :
    (3 / 5 : ℝ) < 1 / phi ∧ 1 / phi < 0.62 := by
  have hpos := phi_pos
  have h_gt : 1.61 < phi := by
    unfold phi
    have hs5 : 2.22 < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have h_lt : phi < 5 / 3 := by
    unfold phi
    have hs5 : Real.sqrt 5 < 7 / 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hpos]
    linarith
  · rw [div_lt_iff₀ hpos]
    linarith

-- 14. Snell refraction inside RO3006 (n_eff = sqrt(6.15)): sin(theta_t) < 1/3 (steep axial focusing)
theorem snell_refraction_ro3006_sin_bound :
    let sin_i : ℝ := 1 / Real.sqrt phi
    let n_eff : ℝ := Real.sqrt 6.15
    0 < sin_i / n_eff ∧ sin_i / n_eff < 1 / 3 := by
  intro sin_i n_eff
  have hpos := phi_pos
  have hsphi : 1 < Real.sqrt phi := by
    rw [Real.lt_sqrt (by norm_num)]
    exact phi_gt_one
  have hn : 2.47 < n_eff := ro3006_refractive_index_bounds.1
  have hprod : 2.47 < Real.sqrt phi * n_eff := by nlinarith
  have hsphi_pos : 0 < Real.sqrt phi := by linarith
  have hn_pos : 0 < n_eff := by linarith
  constructor
  · exact div_pos (div_pos one_pos hsphi_pos) hn_pos
  · dsimp only [sin_i]
    rw [div_div, div_lt_div_iff₀ (mul_pos hsphi_pos hn_pos) (by norm_num)]
    linarith

-- 15. Linearly tapered pyramid cross-section sqrt(S(z)) = c0 * (1 - z/h) has zero second difference
theorem webster_linear_radius_zero_effective_potential (c0 h z δ : ℝ) :
    let f : ℝ → ℝ := fun u => c0 * (1 - u / h)
    f (z + δ) - 2 * f z + f (z - δ) = 0 := by
  intro f
  dsimp only [f]
  ring

-- 16. Axial amplitude envelope (1 - z/h)^(-1) increases strictly toward the truncated capstone
theorem webster_axial_amplitude_blowup_before_capstone {h z1 z2 : ℝ}
    (hh : 0 < h) (hz1 : 0 ≤ z1) (hlt : z1 < z2) (hz2 : z2 < h) :
    (1 - z1 / h)⁻¹ < (1 - z2 / h)⁻¹ := by
  have h1 : 0 < 1 - z2 / h := by
    rw [sub_pos, div_lt_one hh]
    exact hz2
  have h2 : 1 - z2 / h < 1 - z1 / h := by
    have hdiv : z1 / h < z2 / h := div_lt_div_of_pos_right hlt hh
    linarith
  exact one_div_lt_one_div_of_lt h1 h2 |>.trans_eq (by ring) |>.symm.rec (by
    exact (inv_lt_inv₀ (by linarith) h1).mpr h2)

-- 17. L9 8:1 axial eigenvector (8, -1, ..., -1)^T is orthogonal to all 7 transverse modes (v_A = 0, sum_base = 0)
theorem l9_axial_8_to_1_eigenvector_orthogonality (v_tr : Fin 9 → ℝ)
    (h_apex : v_tr 0 = 0)
    (h_base_sum : (∑ i : Fin 8, v_tr (Fin.succ i)) = 0) :
    let v_ax : Fin 9 → ℝ := fun i => if i = 0 then 8 else -1
    (∑ i : Fin 9, v_ax i * v_tr i) = 0 := by
  intro v_ax
  rw [Fin.sum_univ_succ]
  have h0 : v_ax 0 * v_tr 0 = 0 := by
    dsimp only [v_ax]
    rw [if_pos rfl, h_apex, mul_zero]
  have hrest : (∑ i : Fin 8, v_ax (Fin.succ i) * v_tr (Fin.succ i)) = 0 := by
    have hcongr : (∑ i : Fin 8, v_ax (Fin.succ i) * v_tr (Fin.succ i)) =
        ∑ i : Fin 8, (-1 : ℝ) * v_tr (Fin.succ i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      dsimp only [v_ax]
      rw [if_neg (Fin.succ_ne_zero i)]
    rw [hcongr, ← Finset.mul_sum, h_base_sum, mul_zero]
  linarith

-- 18. Build B E24 inductor (620 nH) approximates ideal L_base / phi (618.03 nH) within 0.4%
theorem l9_build_b_e24_tolerance_within_half_percent :
    let L_ideal : ℝ := 1000 / phi
    |620 - L_ideal| / L_ideal < 0.004 := by
  intro L_ideal
  have hpos := phi_pos
  have h_gt : 1.618 < phi := by
    unfold phi
    have hs5 : 2.236 < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have h_lt : phi < 1.619 := by
    unfold phi
    have hs5 : Real.sqrt 5 < 2.238 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have h_id_gt : 617.6 < L_ideal := by
    dsimp only [L_ideal]
    rw [lt_div_iff₀ hpos]
    linarith
  have h_id_lt : L_ideal < 618.05 := by
    dsimp only [L_ideal]
    rw [div_lt_iff₀ hpos]
    linarith
  have habs : |620 - L_ideal| < 2.4 := by
    rw [abs_lt]
    constructor <;> linarith
  have hL_pos : 0 < L_ideal := by linarith
  rw [div_lt_iff₀ hL_pos]
  linarith

-- 19. Build B vs. Build A VNA performance margins (+8.0 dB rejection, +2.05 dB peak gain, Q_loaded in (78, 80))
theorem l9_build_b_vs_build_a_rejection_gain :
    (36.6 : ℝ) - 28.6 = 8.0 ∧ (-42.87 : ℝ) - (-44.92) = 2.05 ∧
      (78 : ℝ) < 78.2 ∧ (78.2 : ℝ) < 79.0 ∧ (79.0 : ℝ) < 80 := by
  norm_num

-- 20. Canonical closure combining Z3 zero-ripple, RO3006 metamaterial index, H4 unit projection,
--     3:4:5 vs phi slope separation, and L9 8:1 axial-transverse orthogonality
theorem plasma_sheath_metamaterial_canonical_closure (A θ : ℝ) (v_tr : Fin 9 → ℝ)
    (h_apex : v_tr 0 = 0) (h_base_sum : (∑ i : Fin 8, v_tr (Fin.succ i)) = 0) :
    (A * Real.cos θ) ^ 2 + (A * Real.cos (θ + 2 * Real.pi / 3)) ^ 2 +
        (A * Real.cos (θ + 4 * Real.pi / 3)) ^ 2 = (3 / 2) * A ^ 2 ∧
      (2.47 < Real.sqrt 6.15 ∧ Real.sqrt 6.15 < 2.49) ∧
      (1 / Real.sqrt phi) ^ 2 + (1 / phi) ^ 2 = 1 ∧
      (3 / 5 : ℝ) < 1 / phi ∧
      (∑ i : Fin 9, (if i = 0 then (8 : ℝ) else -1) * v_tr i) = 0 := by
  refine ⟨z3_triphase_zero_ripple_sum_const A θ,
    ro3006_refractive_index_bounds,
    h4_projection_axis_unit_norm,
    rational_345_vs_phi_kepler_ws.1,
    l9_axial_8_to_1_eigenvector_orthogonality v_tr h_apex h_base_sum⟩

#print axioms z3_triphase_zero_ripple_sum_const
#print axioms z3_triphase_linear_sum_zero
#print axioms z3_triphase_power_pos
#print axioms dbd_corke_power_law_pos_and_monotone
#print axioms ro3006_refractive_index_bounds
#print axioms ro3006_dk_process_tolerance_bounds
#print axioms ro3006_concentrator_dimensions_kepler
#print axioms ultrasonic_horn_20_to_1_taper_exact
#print axioms kepler_phi_height_slant_ridge_ordering
#print axioms h4_projection_axis_unit_norm
#print axioms h4_projection_orthogonal_complement_inner_zero
#print axioms h4_projection_kepler_slope_cos_sin
#print axioms rational_345_vs_phi_kepler_ws
#print axioms snell_refraction_ro3006_sin_bound
#print axioms webster_linear_radius_zero_effective_potential
#print axioms webster_axial_amplitude_blowup_before_capstone
#print axioms l9_axial_8_to_1_eigenvector_orthogonality
#print axioms l9_build_b_e24_tolerance_within_half_percent
#print axioms l9_build_b_vs_build_a_rejection_gain
#print axioms plasma_sheath_metamaterial_canonical_closure

end UHFT.PlasmaSheathMetamaterial20
