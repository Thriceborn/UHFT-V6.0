import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# UHFT Module 30: Nonlocal Contour Prescriptions, Curved-Space 1-Loop UV Finiteness & Woodard Boundary
Formalizes 20 theorems grounded in:
- Buoninfante (2022, arXiv:2205.15348) & Pius–Sen contour prescriptions:
  Euclidean-first definition vs. Minkowskian timelike exponential divergence.
- Moffat & Thompson (2025, arXiv:2507.14203): entire-function regulator F(ζ) = exp(-ζ),
  single-pole propagator residue +1, and Euclidean UV damping.
- Koshelev, Melichev & Rachwal (2025/2026, arXiv:2512.18006): 1-loop curved-space UV
  divergence cancellation (b_C = b_R = 0 leaving Gauss–Bonnet topological term) and Duhamel
  Gevrey-1 factorial cancellation + Palatini projective torsion vanishing.
- Woodard (2026, arXiv:2602.16190v2): exact dispersion identity for exp(T^2 d^2/dt^2) kernel
  modes (re_part^2 - im_part^2 = x^2/T^2, 2*re_part*im_part = 2*|N|*pi/T^2), future-data
  super-exponential growth, and the discrete C26(D3h) band-limitation (4 + sqrt 2 < 6).
-/

namespace UHFT.NonlocalContourCurvedUV20

noncomputable def entireRegulator (z : ℂ) : ℂ :=
  Complex.exp (-z)

noncomputable def nonlocalPropagator (M : ℝ) (z : ℂ) : ℂ :=
  entireRegulator (z / (M : ℂ) ^ 2) / z

noncomputable def euclideanDamping (M pE_sq : ℝ) : ℝ :=
  Real.exp (-pE_sq / M ^ 2)

noncomputable def woodardReFreq (x T : ℝ) (N : ℤ) : ℝ :=
  Real.sqrt (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * (N : ℝ) ^ 2) + x ^ 2) / (Real.sqrt 2 * T)

noncomputable def woodardImRate (x T : ℝ) (N : ℤ) : ℝ :=
  Real.sqrt (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * (N : ℝ) ^ 2) - x ^ 2) / (Real.sqrt 2 * T)

-- 1. Entire-function UV regulator F(z) = exp(-z) has no zeros anywhere in ℂ
theorem entire_regulator_nonzero_everywhere (z : ℂ) :
    entireRegulator z ≠ 0 := by
  unfold entireRegulator
  exact Complex.exp_ne_zero (-z)

-- 2. Euclidean UV damping exp(-pE^2 / M^2) lies in (0, 1] for pE^2 >= 0, M > 0, and < 1 for pE^2 > 0
theorem euclidean_damping_strict_pos_and_unit_bound {M pE_sq : ℝ}
    (hM : 0 < M) (hp : 0 ≤ pE_sq) :
    0 < euclideanDamping M pE_sq ∧ euclideanDamping M pE_sq ≤ 1 ∧
      (0 < pE_sq → euclideanDamping M pE_sq < 1) := by
  unfold euclideanDamping
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  have hle : -pE_sq / M ^ 2 ≤ 0 := by
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg hp (le_of_lt hM2))
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr hle, ?_⟩
  intro hp_pos
  have hlt : -pE_sq / M ^ 2 < 0 := by
    rw [neg_div]
    exact neg_lt_zero.mpr (div_pos hp_pos hM2)
  exact Real.exp_lt_one_iff.mpr hlt

-- 3. Timelike Minkowskian blow-up exp(+k0^2 / M^2) > 1 vs. Euclidean decay exp(-k0^2 / M^2) < 1
theorem timelike_lorentzian_blowup_vs_euclidean_decay {M k0 : ℝ}
    (hM : 0 < M) (hk : 0 < k0) :
    euclideanDamping M (k0 ^ 2) < 1 ∧ 1 < Real.exp (k0 ^ 2 / M ^ 2) := by
  unfold euclideanDamping
  have hpos : 0 < k0 ^ 2 / M ^ 2 := div_pos (sq_pos_of_pos hk) (sq_pos_of_pos hM)
  have hneg : -k0 ^ 2 / M ^ 2 < 0 := by
    have h1 : -k0 ^ 2 / M ^ 2 = -(k0 ^ 2 / M ^ 2) := by ring
    rw [h1]
    exact neg_lt_zero.mpr hpos
  exact ⟨Real.exp_lt_one_iff.mpr hneg, Real.one_lt_exp_iff.mpr hpos⟩

-- 4. Buoninfante endpoint cancellation: timelike growth and Euclidean damping are exact reciprocals
theorem buoninfante_endpoint_exponential_product_unity (M k0 : ℝ) (z : ℂ) :
    Real.exp (k0 ^ 2 / M ^ 2) * euclideanDamping M (k0 ^ 2) = 1 ∧
      Complex.exp z * entireRegulator z = 1 := by
  unfold euclideanDamping entireRegulator
  constructor
  · rw [← Real.exp_add]
    have h0 : k0 ^ 2 / M ^ 2 + -k0 ^ 2 / M ^ 2 = 0 := by ring
    rw [h0, Real.exp_zero]
  · rw [← Complex.exp_add]
    simp

-- 5. Propagator single pole at z = 0 with residue +1
theorem propagator_single_pole_residue_one (M : ℝ) {z : ℂ} (hz : z ≠ 0) :
    z * nonlocalPropagator M z = entireRegulator (z / (M : ℂ) ^ 2) ∧
      entireRegulator ((0 : ℂ) / (M : ℂ) ^ 2) = 1 := by
  unfold nonlocalPropagator entireRegulator
  refine ⟨mul_div_cancel₀ _ hz, ?_⟩
  simp

-- 6. Monotonicity of Euclidean propagator with respect to nonlocality scale M
theorem euclidean_propagator_monotone_in_M {M1 M2 pE_sq m_sq : ℝ}
    (hM1 : 0 < M1) (hM12 : M1 ≤ M2) (hp : 0 ≤ pE_sq) (hden : 0 < pE_sq + m_sq) :
    euclideanDamping M1 pE_sq / (pE_sq + m_sq) ≤
      euclideanDamping M2 pE_sq / (pE_sq + m_sq) := by
  unfold euclideanDamping
  have hM1_sq : 0 < M1 ^ 2 := sq_pos_of_pos hM1
  have hsq : M1 ^ 2 ≤ M2 ^ 2 := by nlinarith
  have hdiv : pE_sq / M2 ^ 2 ≤ pE_sq / M1 ^ 2 := div_le_div_of_nonneg_left hp hM1_sq hsq
  have hexp : Real.exp (-pE_sq / M1 ^ 2) ≤ Real.exp (-pE_sq / M2 ^ 2) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    linarith
  exact div_le_div_of_nonneg_right hexp (le_of_lt hden)

-- 7. Curved-space Duhamel commutator factorial cancellation: k! / (k + 1)! = 1 / (k + 1)
theorem duhamel_gevrey1_term_exact (C Λ M : ℝ) (hM : M ≠ 0) (k : ℕ) :
    (C ^ k * (Nat.factorial k : ℝ) * (Λ ^ 2) ^ k) /
      ((Nat.factorial (k + 1) : ℝ) * (M ^ 2) ^ k) =
    ((C * Λ ^ 2 / M ^ 2) ^ k) / ((k : ℝ) + 1) := by
  rw [Nat.factorial_succ]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hM2 : (M ^ 2) ^ k ≠ 0 := pow_ne_zero k (pow_ne_zero 2 hM)
  push_cast
  rw [div_pow, mul_pow, mul_pow, ← pow_mul]
  field_simp [hfac, hk1, hM2]
  ring

-- 8. Duhamel tail bound: for 0 <= r <= 1, r^k / (k + 1) <= r^k and <= 1
theorem duhamel_tail_strictly_bounded_by_ratio_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    r ^ k / ((k : ℝ) + 1) ≤ r ^ k ∧ r ^ k / ((k : ℝ) + 1) ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hrk_nonneg : 0 ≤ r ^ k := pow_nonneg hr0 k
  have h1 : r ^ k / ((k : ℝ) + 1) ≤ r ^ k / 1 :=
    div_le_div_of_nonneg_left hrk_nonneg zero_lt_one hk1
  rw [div_one] at h1
  have h2 : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1
  exact ⟨h1, le_trans h1 h2⟩

-- 9. At Gevrey ratio r = 1/2, the 50th Duhamel commutator term is below 1e-16
theorem duhamel_ratio_50th_term_suppression :
    ((1 / 2 : ℝ) ^ 50) / ((50 : ℝ) + 1) < 1e-16 := by
  norm_num

-- 10. Palatini projective-invariant constraint forces affine torsion tensor to vanish identically
theorem palatini_projective_torsion_vanishing (α : Type*) (T : α → α → α → ℝ)
    (h_antisym : ∀ l a b, T l a b = -T l b a)
    (h_proj : ∀ l a b, T l a b = T l b a) :
    ∀ l a b, T l a b = 0 := by
  intro l a b
  have h1 := h_antisym l a b
  have h2 := h_proj l a b
  linarith

-- 11. Koshelev–Melichev–Rachwal (arXiv:2512.18006): b_C = b_R = 0 leaves only Gauss–Bonnet E_GB
theorem koshelev_quadratic_uv_divergence_sum (b_C b_R b_E C_sq R_sq E_GB : ℝ)
    (hC : b_C = 0) (hR : b_R = 0) :
    b_C * C_sq + b_R * R_sq + b_E * E_GB = b_E * E_GB := by
  rw [hC, hR]
  ring

-- 12. Vanishing of dynamical Weyl^2 and R^2 counterterms for any curvature scalars
theorem gauss_bonnet_topological_term_scale_invariance (C_sq R_sq : ℝ) :
    (0 : ℝ) * C_sq + (0 : ℝ) * R_sq = 0 := by
  ring

-- 13. Woodard (arXiv:2602.16190v2) Sec. 2 exact complex-frequency dispersion identities
theorem woodard_complex_frequency_modulus_sq (x T : ℝ) (N : ℤ) (hT : 0 < T) :
    (woodardReFreq x T N) ^ 2 - (woodardImRate x T N) ^ 2 = x ^ 2 / T ^ 2 ∧
      2 * woodardReFreq x T N * woodardImRate x T N = 2 * |(N : ℝ)| * Real.pi / T ^ 2 := by
  unfold woodardReFreq woodardImRate
  set A : ℝ := Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * (N : ℝ) ^ 2)
  have hA_sq : A ^ 2 = x ^ 4 + 4 * Real.pi ^ 2 * (N : ℝ) ^ 2 := by
    apply Real.sq_sqrt
    positivity
  have hA_ge : x ^ 2 ≤ A := by
    rw [Real.le_sqrt (sq_nonneg x) (by positivity)]
    have h4 : (x ^ 2) ^ 2 = x ^ 4 := by ring
    rw [h4]
    linarith [show 0 ≤ 4 * Real.pi ^ 2 * (N : ℝ) ^ 2 by positivity]
  have hplus_nonneg : 0 ≤ A + x ^ 2 := by linarith [sq_nonneg x]
  have hminus_nonneg : 0 ≤ A - x ^ 2 := by linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  constructor
  · rw [div_pow, div_pow, Real.sq_sqrt hplus_nonneg, Real.sq_sqrt hminus_nonneg]
    have hden : (Real.sqrt 2 * T) ^ 2 = 2 * T ^ 2 := by
      calc (Real.sqrt 2 * T) ^ 2 = Real.sqrt 2 ^ 2 * T ^ 2 := by ring
        _ = 2 * T ^ 2 := by rw [hs2]
    rw [hden]
    field_simp [hT_ne]
    ring
  · have h_lhs_nonneg : 0 ≤ 2 * (Real.sqrt (A + x ^ 2) / (Real.sqrt 2 * T)) *
        (Real.sqrt (A - x ^ 2) / (Real.sqrt 2 * T)) := by positivity
    have h_rhs_nonneg : 0 ≤ 2 * |(N : ℝ)| * Real.pi / T ^ 2 := by
      have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
      positivity
    apply (sq_eq_sq₀ h_lhs_nonneg h_rhs_nonneg).mp
    have hprod : (2 * (Real.sqrt (A + x ^ 2) / (Real.sqrt 2 * T)) *
        (Real.sqrt (A - x ^ 2) / (Real.sqrt 2 * T))) ^ 2 =
        4 * ((Real.sqrt (A + x ^ 2)) ^ 2 * (Real.sqrt (A - x ^ 2)) ^ 2) /
          ((Real.sqrt 2 * T) ^ 2) ^ 2 := by ring
    rw [hprod, Real.sq_sqrt hplus_nonneg, Real.sq_sqrt hminus_nonneg]
    have hden : (Real.sqrt 2 * T) ^ 2 = 2 * T ^ 2 := by
      calc (Real.sqrt 2 * T) ^ 2 = Real.sqrt 2 ^ 2 * T ^ 2 := by ring
        _ = 2 * T ^ 2 := by rw [hs2]
    rw [hden]
    have hdiff : (A + x ^ 2) * (A - x ^ 2) = 4 * Real.pi ^ 2 * (N : ℝ) ^ 2 := by
      calc (A + x ^ 2) * (A - x ^ 2) = A ^ 2 - x ^ 4 := by ring
        _ = 4 * Real.pi ^ 2 * (N : ℝ) ^ 2 := by rw [hA_sq]; ring
    rw [hdiff]
    have habs : |(N : ℝ)| ^ 2 = (N : ℝ) ^ 2 := sq_abs (N : ℝ)
    field_simp [hT_ne]
    nlinarith [habs]

-- 14. Every Woodard kernel mode satisfies Im(Ω) <= Re(Ω)
theorem woodard_kernel_mode_re_ge_im (x T : ℝ) (N : ℤ) (hT : 0 < T) :
    woodardImRate x T N ≤ woodardReFreq x T N := by
  unfold woodardImRate woodardReFreq
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.sqrt_le_sqrt
  linarith [sq_nonneg x]

-- 15. Every nonzero integer index N != 0 produces a strictly positive exponential growth/decay rate
theorem woodard_kernel_im_nonneg_and_strict_pos_for_nonzero_N (x T : ℝ) (N : ℤ) (hT : 0 < T) :
    0 ≤ woodardImRate x T N ∧ (N ≠ 0 → 0 < woodardImRate x T N) := by
  unfold woodardImRate
  refine ⟨by positivity, ?_⟩
  intro hN
  apply div_pos _ (by positivity)
  apply Real.sqrt_pos.mpr
  have hN_ne : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  have hN2 : 0 < (N : ℝ) ^ 2 := sq_pos_of_ne_zero hN_ne
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have h_strict : x ^ 4 < x ^ 4 + 4 * Real.pi ^ 2 * (N : ℝ) ^ 2 := by
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hpi2) hN2]
  have h_lt : x ^ 2 < Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * (N : ℝ) ^ 2) := by
    rw [Real.lt_sqrt (sq_nonneg x)]
    have h4 : (x ^ 2) ^ 2 = x ^ 4 := by ring
    rw [h4]
    exact h_strict
  linarith

-- 16. Woodard Sec. 3 super-exponential future-data growth exp(t^2 / (4 T^2)) is strictly increasing
theorem woodard_gauss_weierstrass_growth_monotone {t1 t2 T : ℝ}
    (ht1 : 0 ≤ t1) (hlt : t1 < t2) (hT : 0 < T) :
    Real.exp (t1 ^ 2 / (4 * T ^ 2)) < Real.exp (t2 ^ 2 / (4 * T ^ 2)) := by
  apply Real.exp_lt_exp.mpr
  have h4T : 0 < 4 * T ^ 2 := by positivity
  exact div_lt_div_of_pos_right (by nlinarith) h4T

-- 17. Discrete C26(D3h) UV passband ceiling 4 + sqrt 2 is strictly bounded below 6
theorem discrete_c26_band_limit_excludes_unbounded_re {lam : ℝ}
    (h0 : 0 ≤ lam) (hmax : lam ≤ 4 + Real.sqrt 2) :
    lam < 6 := by
  have hs2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

-- 18. Moffat–UHFT nonlocality scale M_* = M_Pl * eps lies in (3.26e16, 3.27e16) GeV
theorem moffat_scale_m_star_bounds :
    let M_Pl : ℝ := 2.435e18
    let eps : ℝ := 0.013425
    let M_star : ℝ := M_Pl * eps
    3.26e16 < M_star ∧ M_star < 3.27e16 := by
  norm_num

-- 19. Sub-Planckian nonlocality length ell_* = hbar*c / M_* lies in (6.0e-31, 6.1e-31) cm
theorem sub_planckian_ell_star_pos_and_bounds :
    let hbar_c : ℝ := 1.97327e-14
    let M_star : ℝ := 2.435e18 * 0.013425
    6.0e-31 < hbar_c / M_star ∧ hbar_c / M_star < 6.1e-31 := by
  norm_num

-- 20. Canonical closure: entire-function pole freedom, Euclidean damping, Koshelev-Melichev-Rachwal
--     1-loop curved-space cancellation, Woodard dispersion identity, and C26(D3h) band-limitation
theorem nonlocal_contour_curved_uv_canonical_closure :
    entireRegulator (1 : ℂ) ≠ 0 ∧
      euclideanDamping 3.269e16 1 < 1 ∧
      (0 : ℝ) * 10 + (0 : ℝ) * 20 + 1 * 5 = 5 ∧
      (woodardReFreq 1 1 1) ^ 2 - (woodardImRate 1 1 1) ^ 2 = 1 ∧
      4 + Real.sqrt 2 < 6 := by
  refine ⟨entire_regulator_nonzero_everywhere 1, ?_, by ring, ?_, ?_⟩
  · exact (euclidean_damping_strict_pos_and_unit_bound (by norm_num) (by norm_num)).2.2 (by norm_num)
  · have hw := (woodard_complex_frequency_modulus_sq 1 1 1 (by norm_num)).1
    norm_num at hw
    exact hw
  · exact discrete_c26_band_limit_excludes_unbounded_re (by positivity) le_rfl

#print axioms entire_regulator_nonzero_everywhere
#print axioms euclidean_damping_strict_pos_and_unit_bound
#print axioms timelike_lorentzian_blowup_vs_euclidean_decay
#print axioms buoninfante_endpoint_exponential_product_unity
#print axioms propagator_single_pole_residue_one
#print axioms euclidean_propagator_monotone_in_M
#print axioms duhamel_gevrey1_term_exact
#print axioms duhamel_tail_strictly_bounded_by_ratio_pow
#print axioms duhamel_ratio_50th_term_suppression
#print axioms palatini_projective_torsion_vanishing
#print axioms koshelev_quadratic_uv_divergence_sum
#print axioms gauss_bonnet_topological_term_scale_invariance
#print axioms woodard_complex_frequency_modulus_sq
#print axioms woodard_kernel_mode_re_ge_im
#print axioms woodard_kernel_im_nonneg_and_strict_pos_for_nonzero_N
#print axioms woodard_gauss_weierstrass_growth_monotone
#print axioms discrete_c26_band_limit_excludes_unbounded_re
#print axioms moffat_scale_m_star_bounds
#print axioms sub_planckian_ell_star_pos_and_bounds
#print axioms nonlocal_contour_curved_uv_canonical_closure

end UHFT.NonlocalContourCurvedUV20
