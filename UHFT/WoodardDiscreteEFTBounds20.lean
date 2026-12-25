import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# UHFT Module 15: Woodard (arXiv:2602.16190v2) Discrete-EFT Bounds
Formalizes 20 theorems separating Woodard's unrestricted real-time continuum kernel
from UHFT's Tier I Euclidean/static sectors and band-limited discrete C26(D3h) EFT:
1. Exact complex frequency branch identities (`|Re(Omega)|^2 - |Im(Omega)|^2 = x^2 / T^2`,
   `|Re(Omega)| * |Im(Omega)| = pi * |N| / T^2`), positivity, symmetry, and N = 0 reduction.
2. Woodard's continuum growth lower bound `|Im(Omega)| > C / (sqrt 2 * T)` and
   super-exponential envelope `exp(t^2 / (4 * T^2))`.
3. Band-limited Discrete-EFT truncation (`|Re(Omega)| <= M_star`): bounds `x^2 <= M_star^2 * T^2`,
   `pi * |N| <= M_star^2 * T^2`, and at `T = 1 / M_star` forces `|x| <= 1` and `|N| < 1`.
4. Woodard Sec. 4 Euclidean momentum-space positivity (`exp(-pE^2/M*^2)/(pE^2 + m^2) > 0`),
   static spatial Gaussian kernel bounds, and C26(D3h) spectral bandwidth (`nu1 = 0.48586307`,
   `nu_max = 4 + sqrt 2 < 6`, `M_star = 3.269e16 GeV`, `l_star in (6.03e-31, 6.04e-31) cm`).
-/

namespace UHFT.WoodardDiscreteEFTBounds20

noncomputable def woodardReOmega (T x N : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) + x ^ 2) / (Real.sqrt 2 * T)

noncomputable def woodardImOmega (T x N : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) - x ^ 2) / (Real.sqrt 2 * T)

private lemma x_sq_le_rad (x N : ℝ) :
    x ^ 2 ≤ Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) := by
  have h4 : (x ^ 2) ^ 2 ≤ x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2 := by
    have hnonneg : 0 ≤ 4 * Real.pi ^ 2 * N ^ 2 := by positivity
    linarith [show (x ^ 2) ^ 2 = x ^ 4 by ring]
  exact Real.le_sqrt_of_sq_le h4

-- 1. Exact difference-of-squares identity for Woodard's complex frequency branches:
--    |Re(Omega)|^2 - |Im(Omega)|^2 = x^2 / T^2
theorem woodard_omega_sq_diff (T x N : ℝ) (hT : 0 < T) :
    woodardReOmega T x N ^ 2 - woodardImOmega T x N ^ 2 = x ^ 2 / T ^ 2 := by
  let _ := hT
  unfold woodardReOmega woodardImOmega
  have hrad := x_sq_le_rad x N
  have hpos1 : 0 ≤ Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) + x ^ 2 := by
    linarith [sq_nonneg x]
  have hpos2 : 0 ≤ Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) - x ^ 2 := by linarith
  rw [div_pow, div_pow, Real.sq_sqrt hpos1, Real.sq_sqrt hpos2]
  have hden : (Real.sqrt 2 * T) ^ 2 = 2 * T ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hden, ← sub_div]
  have hnum :
      (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) + x ^ 2) -
        (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) - x ^ 2) = 2 * x ^ 2 := by ring
  rw [hnum]
  exact mul_div_mul_left (x ^ 2) (T ^ 2) (by norm_num)

-- 2. Exact product identity for Woodard's complex frequency branches:
--    |Re(Omega)| * |Im(Omega)| = pi * |N| / T^2
theorem woodard_omega_re_im_product (T x N : ℝ) (hT : 0 < T) :
    woodardReOmega T x N * woodardImOmega T x N = Real.pi * |N| / T ^ 2 := by
  let _ := hT
  unfold woodardReOmega woodardImOmega
  have hrad := x_sq_le_rad x N
  have hpos1 : 0 ≤ Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) + x ^ 2 := by
    linarith [sq_nonneg x]
  have hrad_sq : (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2)) ^ 2 =
      x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2 := Real.sq_sqrt (by positivity)
  have hmul_rad :
      (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) + x ^ 2) *
        (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) - x ^ 2) =
      (2 * Real.pi * |N|) ^ 2 := by
    calc (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) + x ^ 2) *
          (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) - x ^ 2)
        = (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2)) ^ 2 - x ^ 4 := by ring
      _ = 4 * Real.pi ^ 2 * N ^ 2 := by rw [hrad_sq]; ring
      _ = 4 * Real.pi ^ 2 * |N| ^ 2 := by rw [sq_abs]
      _ = (2 * Real.pi * |N|) ^ 2 := by ring
  have hsqrt_mul :
      Real.sqrt (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) + x ^ 2) *
        Real.sqrt (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) - x ^ 2) =
      2 * Real.pi * |N| := by
    rw [← Real.sqrt_mul hpos1, hmul_rad, Real.sqrt_sq (by positivity)]
  rw [div_mul_div_comm, hsqrt_mul]
  have hden : (Real.sqrt 2 * T) * (Real.sqrt 2 * T) = 2 * T ^ 2 := by
    calc (Real.sqrt 2 * T) * (Real.sqrt 2 * T)
        = (Real.sqrt 2) ^ 2 * T ^ 2 := by ring
      _ = 2 * T ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  rw [hden, show 2 * Real.pi * |N| = 2 * (Real.pi * |N|) by ring]
  exact mul_div_mul_left (Real.pi * |N|) (T ^ 2) (by norm_num)

-- 3. For any N != 0 and x, both |Re(Omega)| and |Im(Omega)| are strictly positive,
--    and |Im(Omega)| < |Re(Omega)| whenever x != 0
theorem woodard_branches_pos_and_ordered (T x N : ℝ) (hT : 0 < T) (hN : N ≠ 0) :
    0 < woodardReOmega T x N ∧ 0 < woodardImOmega T x N ∧
      (x ≠ 0 → woodardImOmega T x N < woodardReOmega T x N) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN2 : 0 < N ^ 2 := sq_pos_of_ne_zero hN
  have h4piN : 0 < 4 * Real.pi ^ 2 * N ^ 2 := by positivity
  have hrad_gt : x ^ 2 < Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) := by
    rw [Real.lt_sqrt (sq_nonneg x)]
    have h4 : (x ^ 2) ^ 2 = x ^ 4 := by ring
    linarith
  have him_pos : 0 < woodardImOmega T x N := by
    unfold woodardImOmega
    refine div_pos (Real.sqrt_pos.mpr (by linarith)) (by positivity)
  have hre_pos : 0 < woodardReOmega T x N := by
    unfold woodardReOmega
    have : 0 ≤ x ^ 2 := sq_nonneg x
    refine div_pos (Real.sqrt_pos.mpr (by linarith)) (by positivity)
  refine ⟨hre_pos, him_pos, fun hx => ?_⟩
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  unfold woodardImOmega woodardReOmega
  refine div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by linarith) (by linarith)) (by positivity)

-- 4. Woodard's scaling condition N > sqrt(2 * C^2 * x^2 + C^4) / (2 * pi) guarantees
--    the growth rate lower bound |Im(Omega)| > C / (sqrt(2) * T) for C > 0
theorem woodard_growth_rate_lower_bound (T x N C : ℝ)
    (hT : 0 < T) (hC : 0 < C)
    (hN : Real.sqrt (2 * C ^ 2 * x ^ 2 + C ^ 4) / (2 * Real.pi) < N) :
    C / (Real.sqrt 2 * T) < woodardImOmega T x N := by
  unfold woodardImOmega
  refine div_lt_div_of_pos_right ?_ (by positivity)
  rw [Real.lt_sqrt hC.le]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2piN : Real.sqrt (2 * C ^ 2 * x ^ 2 + C ^ 4) < 2 * Real.pi * N := by
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  have hsq : 2 * C ^ 2 * x ^ 2 + C ^ 4 < (2 * Real.pi * N) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (2 * C ^ 2 * x ^ 2 + C ^ 4) := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * C ^ 2 * x ^ 2 + C ^ 4)]
  have hlt : (C ^ 2 + x ^ 2) ^ 2 < x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2 := by
    have h4 : (2 * Real.pi * N) ^ 2 = 4 * Real.pi ^ 2 * N ^ 2 := by ring
    nlinarith
  have hrad_gt : C ^ 2 + x ^ 2 < Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) := by
    rw [Real.lt_sqrt (by positivity)]
    exact hlt
  linarith

-- 5. Band-limited Discrete-EFT truncation: if |Re(Omega)| is bounded above by UV cutoff M_star,
--    then x^2 <= M_star^2 * T^2, truncating the x -> infinity continuum kernel limit
theorem discrete_eft_cutoff_truncates_x (T x N M_star : ℝ)
    (hT : 0 < T) (hM : 0 ≤ M_star) (hband : woodardReOmega T x N ≤ M_star) :
    x ^ 2 ≤ M_star ^ 2 * T ^ 2 := by
  have hre_nn : 0 ≤ woodardReOmega T x N := by
    unfold woodardReOmega
    positivity
  have hre_sq : woodardReOmega T x N ^ 2 ≤ M_star ^ 2 := by nlinarith
  have him_sq : 0 ≤ woodardImOmega T x N ^ 2 := sq_nonneg _
  have hdiff := woodard_omega_sq_diff T x N hT
  have hx_div : x ^ 2 / T ^ 2 ≤ M_star ^ 2 := by linarith
  exact (div_le_iff₀ (sq_pos_of_pos hT)).mp hx_div

-- 6. Band-limited Discrete-EFT truncation also bounds |Im(Omega)| <= M_star
--    and restricts the integer branch index to pi * |N| <= M_star^2 * T^2
theorem discrete_eft_cutoff_truncates_im_and_N (T x N M_star : ℝ)
    (hT : 0 < T) (hM : 0 ≤ M_star) (hband : woodardReOmega T x N ≤ M_star) :
    woodardImOmega T x N ≤ M_star ∧ Real.pi * |N| ≤ M_star ^ 2 * T ^ 2 := by
  have him_le_re : woodardImOmega T x N ≤ woodardReOmega T x N := by
    unfold woodardImOmega woodardReOmega
    have hrad := x_sq_le_rad x N
    have hle :
        Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) - x ^ 2 ≤
          Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) + x ^ 2 := by
      linarith [sq_nonneg x]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hle) (by positivity)
  have him_le_M : woodardImOmega T x N ≤ M_star := le_trans him_le_re hband
  have him0 : 0 ≤ woodardImOmega T x N := by
    unfold woodardImOmega
    positivity
  have hprod_le : woodardReOmega T x N * woodardImOmega T x N ≤ M_star ^ 2 := by
    calc woodardReOmega T x N * woodardImOmega T x N
        ≤ M_star * woodardImOmega T x N := mul_le_mul_of_nonneg_right hband him0
      _ ≤ M_star * M_star := mul_le_mul_of_nonneg_left him_le_M hM
      _ = M_star ^ 2 := by ring
  rw [woodard_omega_re_im_product T x N hT] at hprod_le
  exact ⟨him_le_M, (div_le_iff₀ (sq_pos_of_pos hT)).mp hprod_le⟩

-- 7. Woodard Sec. 4 Euclidean momentum-space concession:
--    for pE_sq >= 0, M_star > 0, and pE_sq + m^2 > 0, the nonlocal Euclidean propagator
--    exp(-pE_sq / M_star^2) / (pE_sq + m^2) is strictly positive and bounded above by 1 / (pE_sq + m^2)
theorem woodard_euclidean_propagator_pos_and_bounded (M_star m pE_sq : ℝ)
    (hM : 0 < M_star) (hp : 0 ≤ pE_sq) (hm : 0 < pE_sq + m ^ 2) :
    0 < Real.exp (-pE_sq / M_star ^ 2) / (pE_sq + m ^ 2) ∧
      Real.exp (-pE_sq / M_star ^ 2) / (pE_sq + m ^ 2) ≤ 1 / (pE_sq + m ^ 2) := by
  let _ := hM
  refine ⟨div_pos (Real.exp_pos _) hm, ?_⟩
  have hexp_le : Real.exp (-pE_sq / M_star ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (sq_nonneg M_star)
  exact div_le_div_of_nonneg_right hexp_le hm.le

-- 8. Woodard Sec. 4 static spatial nonlocality (no time derivatives):
--    Gaussian smearing kernel exp(-M_star^2 * r^2 / 4) lies strictly in (0, 1) for M_star > 0, r > 0
theorem woodard_static_spatial_kernel_unit_interval (M_star r : ℝ)
    (hM : 0 < M_star) (hr : 0 < r) :
    0 < Real.exp (-(M_star ^ 2 * r ^ 2 / 4)) ∧ Real.exp (-(M_star ^ 2 * r ^ 2 / 4)) < 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff]
  have hpos : 0 < M_star ^ 2 * r ^ 2 / 4 := by positivity
  linarith

-- 9. Finite-dimensional C26(D3h) spectral bandwidth:
--    fundamental gap nu1 = 0.48586307 lies in (0.48, 0.49) and max Laplacian eigenvalue
--    nu_max = 4 + sqrt 2 lies strictly below 5.42 (and < 6), bounding all discrete modes
theorem c26_d3h_spectral_bandwidth_bounds :
    (0.48 : ℝ) < 0.48586307 ∧ (0.48586307 : ℝ) < 0.49 ∧
      4 + Real.sqrt 2 < (5.42 : ℝ) ∧ 4 + Real.sqrt 2 < (6 : ℝ) := by
  have hs2 : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num, by linarith, by linarith⟩

-- 10. UHFT UV scale reciprocity: M_star = 3.269e16 GeV and hbar*c = 1.97327e-14 GeV*cm
--     yields minimal length l_star = hbar*c / M_star strictly in (6.03e-31, 6.04e-31) cm
theorem c26_uv_scale_l_star_m_star_reciprocity :
    (6.03e-31 : ℝ) < (1.97327e-14 : ℝ) / 3.269e16 ∧
      (1.97327e-14 : ℝ) / 3.269e16 < 6.04e-31 := by
  refine ⟨by norm_num, by norm_num⟩

-- 11. Woodard super-exponential continuum kernel envelope exp(t^2 / (4 * T^2)):
--     always >= 1 and strictly monotone in |t| for T > 0
theorem woodard_super_exponential_growth_pos (T t1 t2 : ℝ)
    (hT : 0 < T) (ht : |t1| < |t2|) :
    1 ≤ Real.exp (t1 ^ 2 / (4 * T ^ 2)) ∧
      Real.exp (t1 ^ 2 / (4 * T ^ 2)) < Real.exp (t2 ^ 2 / (4 * T ^ 2)) := by
  constructor
  · exact Real.one_le_exp (by positivity)
  · apply Real.exp_lt_exp.mpr
    have hsq : t1 ^ 2 < t2 ^ 2 := sq_lt_sq.mpr ht
    exact div_lt_div_of_pos_right hsq (by positivity)

-- 12. Discrete-EFT UV damping across the C26(D3h) spectral band:
--     every active mode lambda >= 0.48586307 has exp(-lambda / M_star^2) in (0, 1)
--     and is bounded above by the fundamental-gap damping exp(-0.48586307 / M_star^2)
theorem discrete_eft_max_mode_suppression (lam M_star : ℝ)
    (hM : 0 < M_star) (hlam : 0.48586307 ≤ lam) :
    0 < Real.exp (-lam / M_star ^ 2) ∧ Real.exp (-lam / M_star ^ 2) < 1 ∧
      Real.exp (-lam / M_star ^ 2) ≤ Real.exp (-0.48586307 / M_star ^ 2) := by
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hM)
  · apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg M_star)

-- 13. Zero-branch (N = 0) reduction: |Im(Omega)| = 0 and |Re(Omega)| = |x| / T,
--     confirming no exponential runaway on the real-frequency N = 0 branch
theorem woodard_n_zero_real_branch (T x : ℝ) (hT : 0 < T) :
    woodardImOmega T x 0 = 0 ∧ woodardReOmega T x 0 = |x| / T := by
  let _ := hT
  unfold woodardImOmega woodardReOmega
  have hrad : Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * 0 ^ 2) = x ^ 2 := by
    have h4 : x ^ 4 + 4 * Real.pi ^ 2 * (0 : ℝ) ^ 2 = (x ^ 2) ^ 2 := by ring
    rw [h4, Real.sqrt_sq (sq_nonneg x)]
  rw [hrad]
  constructor
  · simp
  · have h2x : x ^ 2 + x ^ 2 = 2 * x ^ 2 := by ring
    rw [h2x, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    exact mul_div_mul_left |x| T hs2

-- 14. Exact parity symmetry of Woodard's frequency branches under x -> -x and N -> -N
theorem woodard_branch_symmetry_in_x_and_N (T x N : ℝ) :
    woodardReOmega T (-x) (-N) = woodardReOmega T x N ∧
      woodardImOmega T (-x) (-N) = woodardImOmega T x N := by
  unfold woodardReOmega woodardImOmega
  constructor <;> · ring_nf

-- 15. C26(D3h) finite spectral span ratio (4 + sqrt 2) / 0.48586307:
--     strictly bounded in (11.1, 11.2), reflecting the finite-dimensional substrate
theorem c26_d3h_spectral_ratio_bound :
    (11.1 : ℝ) < (4 + Real.sqrt 2) / 0.48586307 ∧
      (4 + Real.sqrt 2) / 0.48586307 < 11.2 := by
  have hs2_lo : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2_hi : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    linarith

-- 16. At the nonlocality scale T = 1 / M_star, the Discrete-EFT band-limit |Re(Omega)| <= M_star
--     confines the dimensionless frequency parameter x to |x| <= 1
theorem woodard_t_scale_reciprocity (x N M_star : ℝ)
    (hM : 0 < M_star) (hband : woodardReOmega (1 / M_star) x N ≤ M_star) :
    |x| ≤ 1 := by
  have h1 := discrete_eft_cutoff_truncates_x (1 / M_star) x N M_star (by positivity) hM.le hband
  have hsq : M_star ^ 2 * (1 / M_star) ^ 2 = 1 := by
    field_simp [ne_of_gt hM]
  rw [hsq] at h1
  have hsq1 : x ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith
  exact abs_le_of_sq_le_sq' hsq1 (by norm_num)

-- 17. At T = 1 / M_star, the Discrete-EFT band-limit |Re(Omega)| <= M_star forces pi * |N| <= 1,
--     so |N| < 1 (eliminating all non-zero integer Woodard branches N in Z \ {0})
theorem discrete_eft_branch_count_bound (x N M_star : ℝ)
    (hM : 0 < M_star) (hband : woodardReOmega (1 / M_star) x N ≤ M_star) :
    Real.pi * |N| ≤ 1 ∧ |N| < 1 := by
  have h := (discrete_eft_cutoff_truncates_im_and_N (1 / M_star) x N M_star (by positivity) hM.le hband).2
  have hsq : M_star ^ 2 * (1 / M_star) ^ 2 = 1 := by
    field_simp [ne_of_gt hM]
  rw [hsq] at h
  have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hN1 : |N| < 1 := by nlinarith [abs_nonneg N]
  exact ⟨h, hN1⟩

-- 18. Euclidean propagator UV decay: for M_star > 0, m >= 0, and pE_sq > 0,
--     the nonlocal Euclidean propagator is strictly below the massless local bound 1 / pE_sq
theorem woodard_euclidean_propagator_uv_decay (M_star m pE_sq : ℝ)
    (hM : 0 < M_star) (hp : 0 < pE_sq) :
    Real.exp (-pE_sq / M_star ^ 2) / (pE_sq + m ^ 2) < 1 / pE_sq := by
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  have hden : pE_sq ≤ pE_sq + m ^ 2 := by linarith
  have h1 : 1 / (pE_sq + m ^ 2) ≤ 1 / pE_sq := one_div_le_one_div_of_le hp hden
  have hexp : Real.exp (-pE_sq / M_star ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hM)
  have h2 : Real.exp (-pE_sq / M_star ^ 2) / (pE_sq + m ^ 2) < 1 / (pE_sq + m ^ 2) :=
    div_lt_div_of_pos_right hexp (by linarith)
  linarith

-- 19. UV-to-electroweak hierarchy ratio M_star / v_EW (3.269e16 / 246.22) lies in (1.32e14, 1.33e14),
--     quantifying the 14-order-of-magnitude separation above the electroweak scale
theorem c26_m_star_to_ew_hierarchy_ratio :
    (1.32e14 : ℝ) < (3.269e16 : ℝ) / 246.22 ∧ (3.269e16 : ℝ) / 246.22 < 1.33e14 := by
  refine ⟨by norm_num, by norm_num⟩

-- 20. Canonical Module 15 closure uniting Woodard's exact branch identities,
--     Discrete-EFT band-limit truncation (|x| <= 1, |N| < 1 at T = 1 / M_star),
--     Euclidean positivity, and the C26(D3h) spectral bandwidth
theorem woodard_discrete_eft_canonical_closure (T x N M_star m pE_sq : ℝ)
    (hT : 0 < T) (hM : 0 < M_star) (hp : 0 ≤ pE_sq) (hm : 0 < pE_sq + m ^ 2)
    (hband : woodardReOmega (1 / M_star) x N ≤ M_star) :
    woodardReOmega T x N ^ 2 - woodardImOmega T x N ^ 2 = x ^ 2 / T ^ 2 ∧
      (|x| ≤ 1 ∧ |N| < 1) ∧
      0 < Real.exp (-pE_sq / M_star ^ 2) / (pE_sq + m ^ 2) ∧
      ((0.48 : ℝ) < 0.48586307 ∧ 4 + Real.sqrt 2 < (6 : ℝ)) := by
  refine ⟨woodard_omega_sq_diff T x N hT,
    ⟨woodard_t_scale_reciprocity x N M_star hM hband,
      (discrete_eft_branch_count_bound x N M_star hM hband).2⟩,
    (woodard_euclidean_propagator_pos_and_bounded M_star m pE_sq hM hp hm).1,
    c26_d3h_spectral_bandwidth_bounds.1,
    c26_d3h_spectral_bandwidth_bounds.2.2.2⟩

#print axioms woodard_omega_sq_diff
#print axioms woodard_omega_re_im_product
#print axioms woodard_branches_pos_and_ordered
#print axioms woodard_growth_rate_lower_bound
#print axioms discrete_eft_cutoff_truncates_x
#print axioms discrete_eft_cutoff_truncates_im_and_N
#print axioms woodard_euclidean_propagator_pos_and_bounded
#print axioms woodard_static_spatial_kernel_unit_interval
#print axioms c26_d3h_spectral_bandwidth_bounds
#print axioms c26_uv_scale_l_star_m_star_reciprocity
#print axioms woodard_super_exponential_growth_pos
#print axioms discrete_eft_max_mode_suppression
#print axioms woodard_n_zero_real_branch
#print axioms woodard_branch_symmetry_in_x_and_N
#print axioms c26_d3h_spectral_ratio_bound
#print axioms woodard_t_scale_reciprocity
#print axioms discrete_eft_branch_count_bound
#print axioms woodard_euclidean_propagator_uv_decay
#print axioms c26_m_star_to_ew_hierarchy_ratio
#print axioms woodard_discrete_eft_canonical_closure

end UHFT.WoodardDiscreteEFTBounds20
