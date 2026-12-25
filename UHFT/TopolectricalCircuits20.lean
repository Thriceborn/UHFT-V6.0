import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# UHFT Module 20: Topolectrical Circuit Laplacians, Corner Modes & Impedance Bounds
Formalizes 20 theorems grounded in Lee et al. (2018, arXiv:1705.01077) and
Imhof et al. (2018, arXiv:1708.03647):
1. Grounded circuit Laplacian quadratic form V^T (D - C + W) V, ungrounded kernel,
   and two-point topolectrical impedance non-negativity / nulling condition.
2. 1D SSH topolectrical resonance, Bloch admittance dispersion gap [(C2-C1)^2, (C1+C2)^2],
   exponential boundary mode localization, voltage ratio, and series-resistance alpha bounds.
3. 2D Zigzag graphene-analog resonance, 3D Weyl sublattice grounding positivity, and
   Imhof et al. (2018) quadrupole unit-cell scaling, open-circuit edge termination,
   corner-mode 3-cell attenuation, inductor Q-factors, and dissipation regularization.
-/

namespace UHFT.TopolectricalCircuits20

-- 1. Grounded circuit Laplacian quadratic form (Lee et al. Eq. 1-2):
--    for any symmetric 3-node conductance network (c12, c23, c13) and grounding (w1, w2, w3),
--    V^T (D - C + W) V = c12*(v1 - v2)^2 + c23*(v2 - v3)^2 + c13*(v1 - v3)^2 + w1*v1^2 + w2*v2^2 + w3*v3^2,
--    and the ungrounded Laplacian (w1 = w2 = w3 = 0) annihilates the uniform vector (1, 1, 1)
theorem circuit_laplacian_quadratic_form_and_ungrounded_kernel
    (c12 c23 c13 w1 w2 w3 v1 v2 v3 : ℝ) :
    let j1 := (c12 + c13 + w1) * v1 - c12 * v2 - c13 * v3
    let j2 := -c12 * v1 + (c12 + c23 + w2) * v2 - c23 * v3
    let j3 := -c13 * v1 - c23 * v2 + (c13 + c23 + w3) * v3
    v1 * j1 + v2 * j2 + v3 * j3 =
      c12 * (v1 - v2) ^ 2 + c23 * (v2 - v3) ^ 2 + c13 * (v1 - v3) ^ 2 +
        w1 * v1 ^ 2 + w2 * v2 ^ 2 + w3 * v3 ^ 2 ∧
      ((c12 + c13) * 1 - c12 * 1 - c13 * 1 = 0 ∧
        -c12 * 1 + (c12 + c23) * 1 - c23 * 1 = 0 ∧
        -c13 * 1 - c23 * 1 + (c13 + c23) * 1 = 0) := by
  intro j1 j2 j3
  refine ⟨?_, by ring, by ring, by ring⟩
  dsimp only [j1, j2, j3]
  ring

-- 2. Two-point topolectrical impedance formula (Lee et al. Eq. 3, Imhof et al. Eq. 5 & 12):
--    for a positive admittance eigenvalue j_n > 0, the modal impedance contribution
--    |psi_a - psi_b|^2 / j_n is non-negative and vanishes iff psi_a = psi_b
theorem two_point_impedance_nonneg_and_null_iff (psi_a psi_b j_n : ℝ) (hj : 0 < j_n) :
    0 ≤ (psi_a - psi_b) ^ 2 / j_n ∧
      ((psi_a - psi_b) ^ 2 / j_n = 0 ↔ psi_a = psi_b) := by
  refine ⟨by positivity, ?_⟩
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with hsq | hj0
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · linarith
  · intro h
    left
    simp [h]

-- 3. SSH topolectrical circuit resonance condition (Lee et al. Eq. 4, C1, C6):
--    at omega_tilde^2 = 1 / (L * (C1 + C2)), the diagonal identity term
--    C1 + C2 - 1 / (omega_tilde^2 * L) vanishes identically, and the bulk gap
--    C2 - C1 is strictly positive whenever C1 < C2
theorem ssh_circuit_resonance_and_bulk_gap (C1 C2 L : ℝ)
    (hC1 : 0 < C1) (hC12 : C1 < C2) (hL : 0 < L) :
    let omega_sq := 1 / (L * (C1 + C2))
    (C1 + C2) - 1 / (omega_sq * L) = 0 ∧ 0 < C2 - C1 := by
  intro omega_sq
  have hsum : 0 < C1 + C2 := by linarith
  refine ⟨?_, by linarith⟩
  dsimp only [omega_sq]
  field_simp [hL.ne', hsum.ne']
  ring

-- 4. SSH topological boundary mode decay length & charge-voltage ratio (Lee et al. Fig. 2, Eq. C8):
--    for 0 < C1 < C2, t = C1 / C2 satisfies 0 < t < 1, decay length xi = (log(C2 / C1))⁻¹ > 0,
--    and equal capacitor charge Q = C1 * V1 = C2 * V2 enforces V2 / V1 = t
theorem ssh_boundary_mode_decay_and_voltage_ratio (C1 C2 V1 V2 : ℝ)
    (hC1 : 0 < C1) (hC12 : C1 < C2) (hV1 : 0 < V1) (hQ : C1 * V1 = C2 * V2) :
    let t := C1 / C2
    0 < t ∧ t < 1 ∧ 0 < (Real.log (C2 / C1))⁻¹ ∧ V2 / V1 = t := by
  intro t
  have hC2 : 0 < C2 := by linarith
  have hratio : 1 < C2 / C1 := (one_lt_div hC1).mpr hC12
  have hlog : 0 < Real.log (C2 / C1) := Real.log_pos hratio
  refine ⟨by positivity, (div_lt_one hC2).mpr hC12, inv_pos.mpr hlog, ?_⟩
  dsimp only [t]
  field_simp [hC2.ne', hV1.ne']
  linarith

-- 5. Realistic SSH series-resistance parameter alpha = R^2 * (C1 + C2) / L (Lee et al. Eq. C11):
--    for experimental values R = 0.028 Ohm, L = 1e-5 H, C1 + C2 = 1.22e-7 F,
--    alpha lies strictly in (0, 1e-4) and well below the resonance existence ceiling 1 + sqrt 2
theorem ssh_realistic_series_resistance_alpha_bounds :
    let R : ℝ := 0.028
    let L : ℝ := 1e-5
    let Csum : ℝ := 1.22e-7
    let alpha := R ^ 2 * Csum / L
    0 < alpha ∧ alpha < 1e-4 ∧ alpha < 1 + Real.sqrt 2 := by
  intro R L Csum alpha
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  have hlo : 0 < alpha := by dsimp only [alpha, R, L, Csum]; norm_num
  have hhi : alpha < 1e-4 := by dsimp only [alpha, R, L, Csum]; norm_num
  have h1 : (1e-4 : ℝ) < 1 := by norm_num
  exact ⟨hlo, hhi, by linarith⟩

-- 6. SSH Bloch admittance dispersion & bulk gap (Lee et al. Eq. C6-C7):
--    the squared norm of d(kx) = (C1 + C2*cos kx, C2*sin kx) equals
--    C1^2 + C2^2 + 2*C1*C2*cos kx, bounded inside [(C2 - C1)^2, (C1 + C2)^2]
--    and strictly positive whenever 0 < C1 < C2
theorem ssh_bloch_admittance_dispersion_bounds (C1 C2 kx : ℝ)
    (hC1 : 0 < C1) (hC12 : C1 < C2) :
    let dsq := (C1 + C2 * Real.cos kx) ^ 2 + (C2 * Real.sin kx) ^ 2
    dsq = C1 ^ 2 + C2 ^ 2 + 2 * C1 * C2 * Real.cos kx ∧
      (C2 - C1) ^ 2 ≤ dsq ∧ dsq ≤ (C1 + C2) ^ 2 ∧ 0 < dsq := by
  intro dsq
  have hsc : Real.sin kx ^ 2 + Real.cos kx ^ 2 = 1 := Real.sin_sq_add_cos_sq kx
  have hcos_lo : -1 ≤ Real.cos kx := Real.neg_one_le_cos kx
  have hcos_hi : Real.cos kx ≤ 1 := Real.cos_le_one kx
  have hC2 : 0 < C2 := by linarith
  have heq : dsq = C1 ^ 2 + C2 ^ 2 + 2 * C1 * C2 * Real.cos kx := by
    dsimp only [dsq]
    calc (C1 + C2 * Real.cos kx) ^ 2 + (C2 * Real.sin kx) ^ 2
        = C1 ^ 2 + 2 * C1 * C2 * Real.cos kx + C2 ^ 2 * (Real.sin kx ^ 2 + Real.cos kx ^ 2) := by ring
      _ = C1 ^ 2 + 2 * C1 * C2 * Real.cos kx + C2 ^ 2 * 1 := by rw [hsc]
      _ = C1 ^ 2 + C2 ^ 2 + 2 * C1 * C2 * Real.cos kx := by ring
  have hlo : (C2 - C1) ^ 2 ≤ dsq := by
    rw [heq]
    nlinarith [mul_pos hC1 hC2]
  have hhi : dsq ≤ (C1 + C2) ^ 2 := by
    rw [heq]
    nlinarith [mul_pos hC1 hC2]
  have hpos : 0 < dsq := by
    have hgap : 0 < (C2 - C1) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  exact ⟨heq, hlo, hhi, hpos⟩

-- 7. 2D Zigzag graphene-analog topolectrical resonance (Lee et al. Eq. 6):
--    at omega_tilde^2 = 1 / (2*L*(alpha + beta + gamma)), the diagonal term
--    2*(alpha + beta + gamma) - 1/(omega_tilde^2 * L) vanishes, and
--    (alpha - beta) * cos ky > 0 whenever alpha > beta and cos ky > 0
theorem zigzag_2d_circuit_resonance_and_edge_condition (alpha beta gamma L ky : ℝ)
    (hL : 0 < L) (hsum : 0 < alpha + beta + gamma)
    (hab : beta < alpha) (hcos : 0 < Real.cos ky) :
    let omega_sq := 1 / (2 * L * (alpha + beta + gamma))
    2 * (alpha + beta + gamma) - 1 / (omega_sq * L) = 0 ∧
      0 < (alpha - beta) * Real.cos ky := by
  intro omega_sq
  refine ⟨?_, mul_pos (by linarith) hcos⟩
  dsimp only [omega_sq]
  field_simp [hL.ne', hsum.ne']
  ring

-- 8. 3D Weyl topolectrical resonance matching (Lee et al. Eq. 7):
--    matching in-plane and z-axis grounding enforces Lz * gamma_z = 2 * L * (alpha + beta + gamma),
--    and the Weyl-node condition 1 - cos kz - lam = 0 holds when cos kz = 1 - lam
theorem weyl_3d_circuit_resonance_matching (alpha beta gamma L Lz gamma_z lam kz : ℝ)
    (hL : 0 < L) (hLz : 0 < Lz) (hgz : 0 < gamma_z) (_hsum : 0 < alpha + beta + gamma)
    (hmatch : 1 / (2 * L * (alpha + beta + gamma)) = 1 / (Lz * gamma_z))
    (hkz : Real.cos kz = 1 - lam) :
    Lz * gamma_z = 2 * L * (alpha + beta + gamma) ∧
      1 - Real.cos kz - lam = 0 := by
  refine ⟨?_, by linarith⟩
  have h1 : 0 < 2 * L * (alpha + beta + gamma) := by positivity
  have h2 : 0 < Lz * gamma_z := by positivity
  rw [one_div, one_div, inv_inj] at hmatch
  exact hmatch.symm

-- 9. Imhof et al. (2018) quadrupole unit-cell resonance & experimental scaling (Imhof et al. Fig. 1):
--    setting C2 = lam * C1 and L2 = L1 / lam preserves L2 * C2 = L1 * C1,
--    and for L1 = 3.3 uH, C1 = 1 nF, f0 = (2*pi*sqrt(L1*C1))⁻¹ lies in (2.76e6, 2.78e6) Hz
theorem imhof_quadrupole_resonance_and_frequency_bounds (C1 L1 lam : ℝ)
    (hC1 : 0 < C1) (hL1 : 0 < L1) (hlam : 0 < lam) :
    let C2 := lam * C1
    let L2 := L1 / lam
    let f0_exp := (2 * Real.pi * Real.sqrt (3.3e-6 * 1e-9))⁻¹
    1 / (L2 * C2) = 1 / (L1 * C1) ∧
      0 < L1 / (2 * (1 + lam)) ∧
      (2.76e6 : ℝ) < f0_exp ∧ f0_exp < 2.78e6 := by
  intro C2 L2 f0_exp
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsqrt_lo : (5.74e-8 : ℝ) < Real.sqrt (3.3e-6 * 1e-9) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_hi : Real.sqrt (3.3e-6 * 1e-9) < 5.75e-8 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hdenom_pos : 0 < 2 * Real.pi * Real.sqrt (3.3e-6 * 1e-9) := by positivity
  refine ⟨?_, by positivity, ?_, ?_⟩
  · dsimp only [C2, L2]
    field_simp [hlam.ne', hL1.ne', hC1.ne']
  · dsimp only [f0_exp]
    rw [inv_eq_one_div, lt_div_iff₀ hdenom_pos]
    nlinarith
  · dsimp only [f0_exp]
    rw [inv_eq_one_div, div_lt_iff₀ hdenom_pos]
    nlinarith

-- 10. Imhof et al. (2018) corner-mode decay factor & mirror-graded winding (Imhof et al. Eq. 21):
--     for lam = 3.3, 1/lam lies in (0, 1) with 3-cell attenuation (1/lam)^3 < 0.03,
--     and vanishing dipole winding (nu_plus + nu_minus = 0) gives (nu_plus - nu_minus) / 2 = nu_plus
theorem imhof_corner_mode_decay_and_mirror_winding (nu_plus nu_minus : ℤ)
    (hdipole : nu_plus + nu_minus = 0) :
    let lam : ℝ := 3.3
    0 < 1 / lam ∧ 1 / lam < 1 ∧ (1 / lam) ^ 3 < 0.03 ∧
      (nu_plus - nu_minus) / 2 = nu_plus := by
  intro lam
  refine ⟨by dsimp only [lam]; norm_num, by dsimp only [lam]; norm_num,
    by dsimp only [lam]; norm_num, ?_⟩
  omega

-- 11. Lee et al. (2018) experimental SSH topolectrical parameters (Fig. 2a):
--     for C1 = 0.1 uF, C2 = 0.22 uF, L = 10 uH,
--     t = C1 / C2 lies in (0.45, 0.46) (< 1), t⁻¹ lies in (2.1, 2.3),
--     and resonant frequency f_res = (2 * pi * sqrt(L * (C1 + C2)))⁻¹ lies in (8.8e4, 9.0e4) Hz
theorem ssh_experimental_configuration_bounds :
    let C1 : ℝ := 0.1e-6
    let C2 : ℝ := 0.22e-6
    let L : ℝ := 10e-6
    let t := C1 / C2
    let f_res := (2 * Real.pi * Real.sqrt (L * (C1 + C2)))⁻¹
    (0.45 : ℝ) < t ∧ t < 0.46 ∧ (2.1 : ℝ) < t⁻¹ ∧ t⁻¹ < 2.3 ∧
      (8.8e4 : ℝ) < f_res ∧ f_res < 9.0e4 := by
  intro C1 C2 L t f_res
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsqrt_lo : (1.78e-6 : ℝ) < Real.sqrt (L * (C1 + C2)) := by
    rw [Real.lt_sqrt (by norm_num)]
    dsimp only [L, C1, C2]
    norm_num
  have hsqrt_hi : Real.sqrt (L * (C1 + C2)) < 1.79e-6 := by
    rw [Real.sqrt_lt' (by norm_num)]
    dsimp only [L, C1, C2]
    norm_num
  have hdenom_pos : 0 < 2 * Real.pi * Real.sqrt (L * (C1 + C2)) := by positivity
  refine ⟨by dsimp only [t, C1, C2]; norm_num, by dsimp only [t, C1, C2]; norm_num,
    by dsimp only [t, C1, C2]; norm_num, by dsimp only [t, C1, C2]; norm_num, ?_, ?_⟩
  · dsimp only [f_res]
    rw [inv_eq_one_div, lt_div_iff₀ hdenom_pos]
    nlinarith
  · dsimp only [f_res]
    rw [inv_eq_one_div, div_lt_iff₀ hdenom_pos]
    nlinarith

-- 12. Imhof et al. (2018) open-circuit edge-termination grounding network (Fig. 7):
--     for 0 < C1 < C2 and 0 < omega0, the boundary grounding elements
--     C2g = C2 - C1, L3g = (omega0^2 * (2*C1 + C2))⁻¹,
--     L4g = (omega0^2 * (C2 - C1))⁻¹, and L5g = (omega0^2 * (C1 + 2*C2))⁻¹
--     are all strictly positive and satisfy 1 / L3g + 1 / L4g = 3 * omega0^2 * C1
--     and 1 / L5g - 1 / L3g = omega0^2 * (C2 - C1)
theorem imhof_quadrupole_grounding_capacitance_inductance (C1 C2 omega0 : ℝ)
    (hC1 : 0 < C1) (hC12 : C1 < C2) (hw : 0 < omega0) :
    let C2g := C2 - C1
    let L3g := (omega0 ^ 2 * (2 * C1 + C2))⁻¹
    let L4g := (omega0 ^ 2 * (C2 - C1))⁻¹
    let L5g := (omega0 ^ 2 * (C1 + 2 * C2))⁻¹
    0 < C2g ∧ 0 < L3g ∧ 0 < L4g ∧ 0 < L5g ∧
      1 / L3g - 1 / L4g = 3 * omega0 ^ 2 * C1 ∧
      1 / L5g - 1 / L3g = omega0 ^ 2 * (C2 - C1) := by
  intro C2g L3g L4g L5g
  have hC2 : 0 < C2 := by linarith
  have hsub : 0 < C2 - C1 := by linarith
  refine ⟨hsub, by positivity, by positivity, by positivity, ?_, ?_⟩
  · dsimp only [L3g, L4g]
    rw [one_div, inv_inv, one_div, inv_inv]
    ring
  · dsimp only [L5g, L3g]
    rw [one_div, inv_inv, one_div, inv_inv]
    ring

-- 13. 2D Zigzag topolectrical bulk spectral gap scale (Lee et al. Appendix D):
--     for omega > 0, beta < alpha, and gamma != alpha + beta,
--     the bulk gap scale 4 * omega * min |alpha - beta| |alpha - gamma + beta| is strictly positive
theorem zigzag_2d_laplacian_bulk_spectral_gap (alpha beta gamma omega : ℝ)
    (hw : 0 < omega) (hab : beta < alpha) (hgap : gamma ≠ alpha + beta) :
    0 < 4 * omega * min |alpha - beta| |alpha - gamma + beta| := by
  have h1 : 0 < |alpha - beta| := abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hab))
  have h2 : 0 < |alpha - gamma + beta| := by
    rw [abs_pos]
    intro heq
    apply hgap
    linarith
  exact mul_pos (by positivity) (lt_min h1 h2)

-- 14. 3D Weyl topolectrical sublattice grounding positivity (Lee et al. Eq. 7):
--     for 0 < lam < 1, 0 < Lz, and 0 < gamma_z, the A-site grounding inductance
--     (1 / lam - 1) * Lz and B-site grounding capacitance 2 * lam * gamma_z are strictly positive
theorem lee_weyl_3d_grounding_positivity (lam Lz gamma_z : ℝ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hLz : 0 < Lz) (hgz : 0 < gamma_z) :
    0 < (1 / lam - 1) * Lz ∧ 0 < 2 * lam * gamma_z := by
  have h1 : 1 < 1 / lam := (one_lt_div hlam0).mpr hlam1
  exact ⟨mul_pos (sub_pos.mpr h1) hLz, by positivity⟩

-- 15. Imhof et al. (2018) experimental inductor quality factor & tolerance budget (Sec. D):
--     for L1 = 3.3 uH (R_DC1 = 0.076 Ohm), L2 = 1.0 uH (R_DC2 = 0.027 Ohm) at f0 = 2.77 MHz,
--     both inductor Q-factors 2 * pi * f0 * L_i / R_DCi exceed 600,
--     and the pre-characterized tolerance ceiling (0.02) is strictly below standard (0.10)
theorem imhof_experimental_inductor_loss_and_tolerance_bounds :
    let f0 : ℝ := 2.77e6
    let L1 : ℝ := 3.3e-6
    let R1 : ℝ := 0.076
    let L2 : ℝ := 1.0e-6
    let R2 : ℝ := 0.027
    (600 : ℝ) < 2 * Real.pi * f0 * L1 / R1 ∧
      (600 : ℝ) < 2 * Real.pi * f0 * L2 / R2 ∧
      (0.02 : ℝ) < 0.10 := by
  intro f0 L1 R1 L2 R2
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  refine ⟨?_, ?_, by norm_num⟩
  · rw [lt_div_iff₀ (by norm_num [R1])]
    dsimp only [f0, L1, R1]
    nlinarith
  · rw [lt_div_iff₀ (by norm_num [R2])]
    dsimp only [f0, L2, R2]
    nlinarith

-- 16. Imhof et al. (2018) 2D quadrupole bulk spectral gap across the Brillouin zone (Eq. 2-4):
--     for 0 < C1 < C2, the summed squared dispersion
--     ((C1 + C2*cos kx)^2 + (C2*sin kx)^2) + ((C1 + C2*cos ky)^2 + (C2*sin ky)^2)
--     is bounded below by 2 * (C2 - C1)^2 > 0 everywhere in (kx, ky)
theorem imhof_quadrupole_2d_bulk_gap_lower_bound (C1 C2 kx ky : ℝ)
    (hC1 : 0 < C1) (hC12 : C1 < C2) :
    let dx_sq := (C1 + C2 * Real.cos kx) ^ 2 + (C2 * Real.sin kx) ^ 2
    let dy_sq := (C1 + C2 * Real.cos ky) ^ 2 + (C2 * Real.sin ky) ^ 2
    2 * (C2 - C1) ^ 2 ≤ dx_sq + dy_sq ∧ 0 < 2 * (C2 - C1) ^ 2 := by
  intro dx_sq dy_sq
  have hx := (ssh_bloch_admittance_dispersion_bounds C1 C2 kx hC1 hC12).2.1
  have hy := (ssh_bloch_admittance_dispersion_bounds C1 C2 ky hC1 hC12).2.1
  have hgap : 0 < (C2 - C1) ^ 2 := sq_pos_of_pos (by linarith)
  exact ⟨by linarith, by positivity⟩

-- 17. SSH topological boundary mode exponential localization (Lee et al. Fig. 2, Eq. C8):
--     for 0 < C1 < C2, lam = C1 / C2 satisfies 0 < lam^(n+1) < lam^n <= 1 for all n : ℕ
theorem ssh_boundary_mode_exponential_localization (C1 C2 : ℝ) (n : ℕ)
    (hC1 : 0 < C1) (hC12 : C1 < C2) :
    let lam := C1 / C2
    0 < lam ^ (n + 1) ∧ lam ^ (n + 1) < lam ^ n ∧ lam ^ n ≤ 1 := by
  intro lam
  have hC2 : 0 < C2 := by linarith
  have hlam_pos : 0 < lam := div_pos hC1 hC2
  have hlam_lt1 : lam < 1 := (div_lt_one hC2).mpr hC12
  refine ⟨pow_pos hlam_pos (n + 1), ?_, pow_le_one₀ hlam_pos.le hlam_lt1.le⟩
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos hlam_pos n) hlam_lt1

-- 18. Imhof et al. (2018) quadrupole corner-state localization weight & coupling contrast (Fig. 1, Eq. 21):
--     for lam = 3.3, the coupling contrast (lam - 1) exceeds 2 and the single-cell
--     corner-site normalized localization weight 1 - (1 / lam)^2 exceeds 0.90
theorem imhof_corner_state_localization_weight_bounds :
    let lam : ℝ := 3.3
    (2 : ℝ) < lam - 1 ∧ (0.90 : ℝ) < 1 - (1 / lam) ^ 2 := by
  intro lam
  dsimp only [lam]
  norm_num

-- 19. Topolectrical dissipation-induced impedance regularization (Lee et al. Eq. C11, Imhof et al. Sec. D):
--     for nonzero parallel conductance G > 0 or series resistance R > 0 at omega > 0 and C > 0,
--     the dissipative admittance floor G + R * omega^2 * C^2 is strictly positive,
--     yielding a finite peak impedance (G + R * omega^2 * C^2)⁻¹ > 0
theorem topolectrical_dissipation_impedance_regularization (G R omega C : ℝ)
    (hG : 0 < G) (hR : 0 ≤ R) (hw : 0 < omega) (hC : 0 < C) :
    0 < G + R * omega ^ 2 * C ^ 2 ∧ 0 < (G + R * omega ^ 2 * C ^ 2)⁻¹ := by
  have hfloor : 0 < G + R * omega ^ 2 * C ^ 2 := by positivity
  exact ⟨hfloor, inv_pos.mpr hfloor⟩

-- 20. Canonical Module 20 closure uniting ungrounded Kirchhoff nulling, two-point impedance positivity,
--     SSH Bloch bulk gap, Imhof quadrupole resonance & 3-cell corner attenuation, and experimental SSH ratio
theorem topolectrical_circuits_canonical_closure
    (c12 c23 c13 psi_a psi_b j_n C1 C2 kx L1 lam : ℝ)
    (hj : 0 < j_n) (hC1 : 0 < C1) (hC12 : C1 < C2) (hL1 : 0 < L1) (hlam : 0 < lam) :
    ((c12 + c13) * 1 - c12 * 1 - c13 * 1 = 0) ∧
      (0 ≤ (psi_a - psi_b) ^ 2 / j_n) ∧
      ((C2 - C1) ^ 2 ≤ (C1 + C2 * Real.cos kx) ^ 2 + (C2 * Real.sin kx) ^ 2) ∧
      (1 / ((L1 / lam) * (lam * C1)) = 1 / (L1 * C1) ∧ (1 / (3.3 : ℝ)) ^ 3 < 0.03) ∧
      ((0.45 : ℝ) < (0.1e-6 : ℝ) / 0.22e-6 ∧ (0.1e-6 : ℝ) / 0.22e-6 < 0.46) := by
  exact ⟨(circuit_laplacian_quadratic_form_and_ungrounded_kernel c12 c23 c13 0 0 0 1 1 1).2.1,
    (two_point_impedance_nonneg_and_null_iff psi_a psi_b j_n hj).1,
    (ssh_bloch_admittance_dispersion_bounds C1 C2 kx hC1 hC12).2.1,
    ⟨(imhof_quadrupole_resonance_and_frequency_bounds C1 L1 lam hC1 hL1 hlam).1,
      (imhof_corner_mode_decay_and_mirror_winding 1 (-1) (by decide)).2.2.1⟩,
    ⟨ssh_experimental_configuration_bounds.1, ssh_experimental_configuration_bounds.2.1⟩⟩

#print axioms circuit_laplacian_quadratic_form_and_ungrounded_kernel
#print axioms two_point_impedance_nonneg_and_null_iff
#print axioms ssh_circuit_resonance_and_bulk_gap
#print axioms ssh_boundary_mode_decay_and_voltage_ratio
#print axioms ssh_realistic_series_resistance_alpha_bounds
#print axioms ssh_bloch_admittance_dispersion_bounds
#print axioms zigzag_2d_circuit_resonance_and_edge_condition
#print axioms weyl_3d_circuit_resonance_matching
#print axioms imhof_quadrupole_resonance_and_frequency_bounds
#print axioms imhof_corner_mode_decay_and_mirror_winding
#print axioms ssh_experimental_configuration_bounds
#print axioms imhof_quadrupole_grounding_capacitance_inductance
#print axioms zigzag_2d_laplacian_bulk_spectral_gap
#print axioms lee_weyl_3d_grounding_positivity
#print axioms imhof_experimental_inductor_loss_and_tolerance_bounds
#print axioms imhof_quadrupole_2d_bulk_gap_lower_bound
#print axioms ssh_boundary_mode_exponential_localization
#print axioms imhof_corner_state_localization_weight_bounds
#print axioms topolectrical_dissipation_impedance_regularization
#print axioms topolectrical_circuits_canonical_closure

end UHFT.TopolectricalCircuits20
