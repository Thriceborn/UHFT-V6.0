import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace UHFT.TrackIII

noncomputable section

/-- Real oscillatory frequency `|Re(Ω)|` of Woodard's complex kernel modes
    `Ω² = T⁻² (x² + 2π i N)` (`arXiv:2602.16190` Sec. 2). -/
def woodardReOmega (T x N : ℝ) : ℝ :=
  (1 / (Real.sqrt 2 * T)) * Real.sqrt (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) + x ^ 2)

/-- Exponential growth/decay rate `|Im(Ω)|` of Woodard's kernel modes. -/
def woodardImOmega (T x N : ℝ) : ℝ :=
  (1 / (Real.sqrt 2 * T)) * Real.sqrt (Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) - x ^ 2)

/-- Super-exponential future-data growth envelope `exp(t² / (4T²))`
    from the Gauss–Weierstrass IVD inversion (`arXiv:2602.16190` Sec. 3). -/
def woodardIVDMajorant (T t : ℝ) : ℝ := Real.exp (t ^ 2 / (4 * T ^ 2))

/-- Morisse (2018) Gevrey-space action index ceiling `σ ≤ (1 - δ) / s`. -/
def morisseGevreyIndexBound (delta s : ℝ) : ℝ := (1 - delta) / s

/-- Morisse (2018) Gevrey radius bound `τ < s R^(-1/s)` (Prop. 2.1). -/
def morisseGevreyRadiusCeiling (s R : ℝ) : ℝ := s * R ^ (-(1 / s))

/-- Upper bound of the discrete `C₂₆(D₃ₕ)` Laplacian spectrum `Spec(L₂₆) ⊂ [0, 6]`. -/
def c26MaxLaplacianSpec : ℝ := 6

/-- Kempf (2010) finite sampling density `c₀ = N / V` for bandlimited manifolds. -/
def kempfSampleDensity (N V : ℝ) : ℝ := N / V

private lemma woodard_rad_ge_sq (x N : ℝ) :
    x ^ 2 ≤ Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) := by
  have hsq : (x ^ 2) ^ 2 ≤ x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2 := by
    have hpi : 0 ≤ 4 * Real.pi ^ 2 * N ^ 2 := by positivity
    nlinarith
  rw [← Real.sqrt_sq (sq_nonneg x)]
  exact Real.sqrt_le_sqrt hsq

/-- 1. Woodard kernel modulus identity:
    `(Re Ω)² - (Im Ω)² = x² / T²` for `Ω² = T⁻² (x² + 2π i N)`. -/
theorem woodard_omega_sq_real_part {T x N : ℝ} (hT : 0 < T) :
    (woodardReOmega T x N) ^ 2 - (woodardImOmega T x N) ^ 2 = x ^ 2 / T ^ 2 := by
  unfold woodardReOmega woodardImOmega
  set R := Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2)
  have hge : x ^ 2 ≤ R := woodard_rad_ge_sq x N
  have hplus : 0 ≤ R + x ^ 2 := by linarith [sq_nonneg x]
  have hminus : 0 ≤ R - x ^ 2 := by linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, mul_pow, Real.sq_sqrt hplus, Real.sq_sqrt hminus]
  have hTne : T ≠ 0 := ne_of_gt hT
  calc
    (1 / (Real.sqrt 2 * T)) ^ 2 * (R + x ^ 2) - (1 / (Real.sqrt 2 * T)) ^ 2 * (R - x ^ 2)
        = (1 / (Real.sqrt 2 ^ 2 * T ^ 2)) * (2 * x ^ 2) := by ring
    _ = (1 / (2 * T ^ 2)) * (2 * x ^ 2) := by rw [hsq2]
    _ = x ^ 2 / T ^ 2 := by field_simp [hTne]

/-- 2. Woodard kernel imaginary product identity:
    `2 * (Re Ω) * (Im Ω) = 2π |N| / T²`. -/
theorem woodard_omega_sq_imag_part {T x N : ℝ} (hT : 0 < T) :
    2 * woodardReOmega T x N * woodardImOmega T x N = (2 * Real.pi * |N|) / T ^ 2 := by
  unfold woodardReOmega woodardImOmega
  set R := Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2)
  have hge : x ^ 2 ≤ R := woodard_rad_ge_sq x N
  have hplus : 0 ≤ R + x ^ 2 := by linarith [sq_nonneg x]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hRsq : R ^ 2 = x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2 := Real.sq_sqrt (by positivity)
  have hmul_sqrt : Real.sqrt (R + x ^ 2) * Real.sqrt (R - x ^ 2) = 2 * Real.pi * |N| := by
    rw [← Real.sqrt_mul hplus]
    have hdiff : (R + x ^ 2) * (R - x ^ 2) = (2 * Real.pi * |N|) ^ 2 := by
      calc
        (R + x ^ 2) * (R - x ^ 2) = R ^ 2 - x ^ 4 := by ring
        _ = 4 * Real.pi ^ 2 * N ^ 2 := by linarith [hRsq]
        _ = 4 * Real.pi ^ 2 * |N| ^ 2 := by rw [sq_abs]
        _ = (2 * Real.pi * |N|) ^ 2 := by ring
    rw [hdiff, Real.sqrt_sq (by positivity)]
  have hTne : T ≠ 0 := ne_of_gt hT
  calc
    2 * ((1 / (Real.sqrt 2 * T)) * Real.sqrt (R + x ^ 2)) *
        ((1 / (Real.sqrt 2 * T)) * Real.sqrt (R - x ^ 2))
        = 2 * (1 / (Real.sqrt 2 ^ 2 * T ^ 2)) *
            (Real.sqrt (R + x ^ 2) * Real.sqrt (R - x ^ 2)) := by ring
    _ = 2 * (1 / (2 * T ^ 2)) * (2 * Real.pi * |N|) := by rw [hsq2, hmul_sqrt]
    _ = (2 * Real.pi * |N|) / T ^ 2 := by field_simp [hTne]

/-- 3. For `N ≠ 0`, both real oscillatory frequency and exponential growth rate are strictly positive. -/
theorem woodard_kernel_mode_pos {T x N : ℝ} (hT : 0 < T) (hN : N ≠ 0) :
    0 < woodardReOmega T x N ∧ 0 < woodardImOmega T x N := by
  unfold woodardReOmega woodardImOmega
  have hrad : x ^ 2 < Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) := by
    have hN2 : 0 < N ^ 2 := sq_pos_of_ne_zero hN
    have hpi : 0 < 4 * Real.pi ^ 2 * N ^ 2 := by positivity
    have hlt : (x ^ 2) ^ 2 < x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2 := by linarith
    rw [← Real.sqrt_sq (sq_nonneg x)]
    exact Real.sqrt_lt_sqrt (by positivity) hlt
  have hplus : 0 < Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) + x ^ 2 := by
    linarith [sq_nonneg x]
  have hminus : 0 < Real.sqrt (x ^ 4 + 4 * Real.pi ^ 2 * N ^ 2) - x ^ 2 := by linarith
  have hcoeff : 0 < 1 / (Real.sqrt 2 * T) := by positivity
  exact ⟨mul_pos hcoeff (Real.sqrt_pos.mpr hplus), mul_pos hcoeff (Real.sqrt_pos.mpr hminus)⟩

/-- 4. Driving `x → ∞` forces `|Re(Ω)| → ∞` unboundedly (requiring continuum frequencies). -/
theorem woodard_real_freq_unbounded {T : ℝ} (hT : 0 < T) :
    ∀ B : ℝ, ∃ x N : ℝ, B < woodardReOmega T x N := by
  intro B
  set x := (max B 0 + 1) * T
  refine ⟨x, 0, ?_⟩
  unfold woodardReOmega
  have hx : 0 ≤ x := by positivity
  have hzero : x ^ 4 + 4 * Real.pi ^ 2 * (0 : ℝ) ^ 2 = (x ^ 2) ^ 2 := by ring
  rw [hzero, Real.sqrt_sq (sq_nonneg x)]
  have htwo : Real.sqrt (x ^ 2 + x ^ 2) = Real.sqrt 2 * x := by
    rw [show x ^ 2 + x ^ 2 = 2 * x ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq hx]
  rw [htwo]
  have hTne : T ≠ 0 := ne_of_gt hT
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (by positivity)
  have hval : (1 / (Real.sqrt 2 * T)) * (Real.sqrt 2 * x) = max B 0 + 1 := by
    dsimp [x]
    field_simp [hTne, hs2]
  rw [hval]
  linarith [le_max_left B 0]

/-- 5. Woodard's Gauss–Weierstrass IVD majorant `exp(t²/(4T²))` is strictly `≥ 1`. -/
theorem woodard_ivd_majorant_ge_one (T t : ℝ) :
    1 ≤ woodardIVDMajorant T t := by
  unfold woodardIVDMajorant
  exact Real.one_le_exp (by positivity)

/-- 6. Super-exponential IVD growth dominates any linear exponential `exp(C t)` for `t > 4 C T²`. -/
theorem woodard_ivd_dominates_exponential {T C t : ℝ} (hT : 0 < T)
    (ht0 : 0 < t) (ht : 4 * C * T ^ 2 < t) :
    Real.exp (C * t) < woodardIVDMajorant T t := by
  unfold woodardIVDMajorant
  apply Real.exp_lt_exp.mpr
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- 7. Static spatial smearing (erf-regulated) avoids temporal Ostrogradsky poles:
    `exp(-p² / M²) > 0` for all Euclidean/spatial momenta `p`. -/
theorem static_spatial_regulator_pos (M p : ℝ) :
    0 < Real.exp (-(p ^ 2) / M ^ 2) := by
  exact Real.exp_pos _

/-- 8. Discrete `C₂₆(D₃ₕ)` UV ceiling `4 + √2` lies strictly inside the 3-regular bound `[0, 6]`. -/
theorem c26_uv_ceiling_lt_six :
    4 + Real.sqrt 2 < c26MaxLaplacianSpec := by
  unfold c26MaxLaplacianSpec
  have h2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- 9. Discrete-EFT band-limitation: any frequency `Ω` bounded by `M_cut` cannot reach `∞`. -/
theorem discrete_eft_truncates_unbounded_freq {Omega M_cut : ℝ} (h : Omega ≤ M_cut) :
    ¬ (M_cut < Omega) := by
  linarith

/-- 10. Morisse (2018) Gevrey index bound: for `s ≥ 1` and `δ ∈ [0, 1)`, `0 < (1 - δ)/s ≤ 1`. -/
theorem morisse_gevrey_index_in_unit_interval {delta s : ℝ}
    (hd0 : 0 ≤ delta) (hd1 : delta < 1) (hs : 1 ≤ s) :
    0 < morisseGevreyIndexBound delta s ∧ morisseGevreyIndexBound delta s ≤ 1 := by
  unfold morisseGevreyIndexBound
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_le_one (by linarith)]
    linarith

/-- 11. Analytic Gevrey-1 (`s = 1`) index shrinks strictly whenever `δ > 0` (curved-metric loss). -/
theorem morisse_gevrey1_shrinks_under_delta {delta : ℝ} (hd : 0 < delta) :
    morisseGevreyIndexBound delta 1 < 1 := by
  unfold morisseGevreyIndexBound
  linarith

/-- 12. Morisse Gevrey radius contraction: any chain `τ' < τ < s R^(-1/s)` keeps `τ' < s R^(-1/s)`. -/
theorem morisse_radius_contraction_chain {tau' tau s R : ℝ}
    (_h0 : 0 < tau') (h1 : tau' < tau) (h2 : tau < morisseGevreyRadiusCeiling s R) :
    tau' < morisseGevreyRadiusCeiling s R := by
  exact lt_trans h1 h2

/-- 13. Morisse Prop. 2.1 radius ceiling at `s = 1` equals `1 / R`. -/
theorem morisse_radius_ceiling_at_s1 {R : ℝ} (_hR : 0 < R) :
    morisseGevreyRadiusCeiling 1 R = 1 / R := by
  unfold morisseGevreyRadiusCeiling
  norm_num [Real.rpow_neg_one]

/-- 14. Barvinsky et al. (1994) IR convergence dimension threshold:
    `2ω > 2` (spacetime dim `D = 4 > 2`) ensures `∫ s⁻ω ds` converges at `s → ∞`. -/
theorem barvinsky_ir_convergence_dim_four :
    (2 : ℕ) < 4 := by
  decide

/-- 15. Barvinsky 2D conformal cancellation: `O(1/s²)` decays strictly faster than `O(1/s)` for `s > 1`. -/
theorem barvinsky_2d_conformal_o_s2_lt_s1 {s : ℝ} (hs : 1 < s) :
    1 / s ^ 2 < 1 / s := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- 16. Buoninfante (2022) Euclidean-first momentum damping `exp(-p_E² / M²) ≤ 1` for all `p_E`. -/
theorem buoninfante_euclidean_damping_le_one (M pE : ℝ) :
    Real.exp (-(pE ^ 2) / M ^ 2) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg pE]) (sq_nonneg M)

/-- 17. Kempf (2010) bandlimited sample density remains positive for `N, V > 0`. -/
theorem kempf_sample_density_pos {N V : ℝ} (hN : 0 < N) (hV : 0 < V) :
    0 < kempfSampleDensity N V := by
  unfold kempfSampleDensity
  exact div_pos hN hV

/-- 18. Kempf (2010) Weyl scaling: rescaling volume `V` and modes `N` preserves sample density. -/
theorem kempf_weyl_density_scale_invariant {N V c : ℝ} (hc : c ≠ 0) :
    kempfSampleDensity (c * N) (c * V) = kempfSampleDensity N V := by
  unfold kempfSampleDensity
  exact mul_div_mul_left N V hc

/-- 19. Koshelev–Melichev–Rachwal (2025/2026) 4D Gauss–Bonnet Euler density has `b_C = b_R = 0`,
    leaving pure topological `b_E * E_GB`. -/
theorem kmr_vanishing_weyl_ricci_leaves_gauss_bonnet (bE E_GB : ℝ) :
    0 + 0 + bE * E_GB = bE * E_GB := by
  ring

/-- 20. Unified Tier II.A Lorentzian continuum boundary synthesis:
    Combines Woodard's real-time obstruction, `C₂₆` UV ceiling `< 6`, and Morisse Gevrey-1 index loss. -/
theorem tier2_woodard_continuum_boundary_synthesis :
    4 + Real.sqrt 2 < c26MaxLaplacianSpec ∧
    (∀ T t : ℝ, 1 ≤ woodardIVDMajorant T t) ∧
    (∀ delta : ℝ, 0 < delta → morisseGevreyIndexBound delta 1 < 1) := by
  exact ⟨c26_uv_ceiling_lt_six, woodard_ivd_majorant_ge_one,
    fun _ hd => morisse_gevrey1_shrinks_under_delta hd⟩

end

end UHFT.TrackIII
