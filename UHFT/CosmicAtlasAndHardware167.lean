import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace UHFT.CosmicAtlasAndHardware167

/-- Kerr tortoise-coordinate near-horizon echo round-trip delay (G = c = 1):
    2Δt_echo = 4 M r_+ / (r_+ - r_-) * ln(2 M / ε),
    where r_± = M (1 ± √(1 - χ²)). -/
noncomputable def kerrEchoDelay (M χ ε : ℝ) : ℝ :=
  (2 * M * (1 + Real.sqrt (1 - χ ^ 2)) / Real.sqrt (1 - χ ^ 2)) * Real.log (2 * M / ε)

/-- Near-horizon echo frequency comb spacing Δf_echo = 1 / (2Δt_echo). -/
noncomputable def kerrEchoFreq (M χ ε : ℝ) : ℝ :=
  1 / (2 * kerrEchoDelay M χ ε)

/-- Adelic Scale-Chain rung L_N = ℓ_* · α_scale^N. -/
def adelicRung (ℓ_star α : ℝ) (N : ℕ) : ℝ :=
  ℓ_star * α ^ N

/-- Ruthroff eighth-wave transmission-line transformer (TLT) passband condition:
    f · ℓ ≤ c · v_f / 8. -/
def ruthroffEighthWaveBound (f ℓ c vf : ℝ) : Prop :=
  f * ℓ ≤ c * vf / 8

/-- Theorem 1 (Cosmic Atlas — Kerr Echo Comb Monotonicity):
    Increasing remnant mass M or dimensionless spin χ ∈ [0, 1) increases the
    near-horizon cavity delay and strictly/weakly lowers the echo comb spacing Δf_echo. -/
theorem kerr_echo_freq_antitone_mass_and_spin
    (M₁ M₂ χ₁ χ₂ ε : ℝ)
    (hε : 0 < ε) (hM₁ : ε < 2 * M₁) (hM₁₂ : M₁ ≤ M₂)
    (hχ₁_nonneg : 0 ≤ χ₁) (hχ₁₂ : χ₁ ≤ χ₂) (hχ₂_lt : χ₂ < 1) :
    kerrEchoFreq M₂ χ₂ ε ≤ kerrEchoFreq M₁ χ₁ ε := by
  unfold kerrEchoFreq kerrEchoDelay
  set s₁ := Real.sqrt (1 - χ₁ ^ 2)
  set s₂ := Real.sqrt (1 - χ₂ ^ 2)
  have hχ₂_nonneg : 0 ≤ χ₂ := le_trans hχ₁_nonneg hχ₁₂
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by nlinarith)
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (by nlinarith)
  have hs₂₁ : s₂ ≤ s₁ := Real.sqrt_le_sqrt (by nlinarith)
  have h_eq₁ : (1 + s₁) / s₁ = 1 / s₁ + 1 := by rw [add_div, div_self hs₁_pos.ne']
  have h_eq₂ : (1 + s₂) / s₂ = 1 / s₂ + 1 := by rw [add_div, div_self hs₂_pos.ne']
  have h_inv : 1 / s₁ ≤ 1 / s₂ := one_div_le_one_div_of_le hs₂_pos hs₂₁
  have h_rat : (1 + s₁) / s₁ ≤ (1 + s₂) / s₂ := by linarith
  have h_rat_pos : 0 < (1 + s₁) / s₁ := by positivity
  have hM₁_pos : 0 < M₁ := by linarith
  have h_arg₁_pos : 0 < 2 * M₁ / ε := by positivity
  have h_one_lt : 1 < 2 * M₁ / ε := by
    rw [lt_div_iff₀ hε]
    linarith
  have h_log₁_pos : 0 < Real.log (2 * M₁ / ε) := Real.log_pos h_one_lt
  have h_arg_le : 2 * M₁ / ε ≤ 2 * M₂ / ε :=
    div_le_div_of_nonneg_right (by linarith) hε.le
  have h_log_le : Real.log (2 * M₁ / ε) ≤ Real.log (2 * M₂ / ε) :=
    Real.log_le_log h_arg₁_pos h_arg_le
  have h_pref₁_pos : 0 < 2 * M₁ * (1 + s₁) / s₁ := by positivity
  have h_pref_le : 2 * M₁ * (1 + s₁) / s₁ ≤ 2 * M₂ * (1 + s₂) / s₂ := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul (by linarith) h_rat h_rat_pos.le (by linarith)
  have h_delay_pos : 0 < (2 * M₁ * (1 + s₁) / s₁) * Real.log (2 * M₁ / ε) :=
    mul_pos h_pref₁_pos h_log₁_pos
  have h_delay_le :
      (2 * M₁ * (1 + s₁) / s₁) * Real.log (2 * M₁ / ε) ≤
      (2 * M₂ * (1 + s₂) / s₂) * Real.log (2 * M₂ / ε) :=
    mul_le_mul h_pref_le h_log_le h_log₁_pos.le (le_trans h_pref₁_pos.le h_pref_le)
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- Theorem 2 (Cosmic Atlas — Corrected Adelic Scale-Chain Window N = 23..32):
    For ℓ_* > 0 and α > 74, the astrophysical/cosmological rungs N = 23 (1 AU),
    N = 28 (Sgr A* / Milky Way), and N = 32 (super-horizon) are strictly ordered,
    with L_32 = α^9 · L_23 and α^31 < α^76. -/
theorem adelic_rung_astrophysical_window
    (ℓ_star α : ℝ) (hℓ : 0 < ℓ_star) (hα : 74 < α) :
    adelicRung ℓ_star α 23 < adelicRung ℓ_star α 28 ∧
    adelicRung ℓ_star α 28 < adelicRung ℓ_star α 32 ∧
    adelicRung ℓ_star α 32 = α ^ 9 * adelicRung ℓ_star α 23 ∧
    α ^ 31 < α ^ 76 := by
  unfold adelicRung
  have hα1 : 1 < α := by linarith
  refine ⟨mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hα1 (by norm_num)) hℓ,
          mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hα1 (by norm_num)) hℓ,
          ?_,
          pow_lt_pow_right₀ hα1 (by norm_num)⟩
  rw [mul_left_comm, ← pow_add]

/-- Theorem 3 (Hardware 1B — Ruthroff Eighth-Wave Length Ceiling):
    For any positive wave speed c, velocity factor v_f, and operating frequency f,
    the Ruthroff condition f · ℓ ≤ c · v_f / 8 caps winding length at ℓ ≤ (c · v_f)/(8 f),
    which strictly shrinks as operating frequency increases (f₁ < f₂). -/
theorem ruthroff_length_ceiling_and_antitone
    (f₁ f₂ ℓ c vf : ℝ)
    (hc : 0 < c) (hvf : 0 < vf) (hf₁ : 0 < f₁) (hf₁₂ : f₁ < f₂)
    (hℓ : 0 < ℓ) (hbound : ruthroffEighthWaveBound f₂ ℓ c vf) :
    ℓ ≤ (c * vf) / (8 * f₂) ∧ (c * vf) / (8 * f₂) < (c * vf) / (8 * f₁) := by
  unfold ruthroffEighthWaveBound at hbound
  let _ := hℓ
  have hf₂ : 0 < f₂ := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · exact div_lt_div_of_pos_left (mul_pos hc hvf) (by positivity) (by linarith)

/-- Theorem 4 (Hardware 2A — Passive Loss-Bias Stability Shift Γ → Γ + I):
    Shifting a normalized gain/loss profile γ ∈ [-1, 1] by +1 yields non-negative
    shunt damping g_c (γ + 1) ≥ 0, and any damped modal pole s ∈ ℂ satisfying
    s² + g_c (γ + 1) s + ν = 0 with ν > 0 and γ + 1 > 0 has strictly negative
    real part (Re(s) < 0), ruling out linear self-oscillation on Testbed 2A. -/
theorem passive_loss_bias_stability
    (g_c γ ν : ℝ) (s : ℂ)
    (hg : 0 < g_c) (hγ_lo : -1 < γ) (hγ_hi : γ ≤ 1) (hν : 0 < ν)
    (hchar : s ^ 2 + (g_c * (γ + 1) : ℂ) * s + (ν : ℂ) = 0) :
    0 < g_c * (γ + 1) ∧ s.re < 0 := by
  let _ := hγ_hi
  have hdamp : 0 < g_c * (γ + 1) := mul_pos hg (by linarith)
  refine ⟨hdamp, ?_⟩
  have hre := congr_arg Complex.re hchar
  have him := congr_arg Complex.im hchar
  simp [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im] at hre him
  by_contra hle
  push Not at hle
  have h_lin : 0 < 2 * s.re + g_c * (γ + 1) := by linarith
  have him_fac : (2 * s.re + g_c * (γ + 1)) * s.im = 0 := by linarith
  have h_im_zero : s.im = 0 := (mul_eq_zero.mp him_fac).resolve_left h_lin.ne'
  rw [h_im_zero] at hre
  nlinarith

#print axioms kerr_echo_freq_antitone_mass_and_spin
#print axioms adelic_rung_astrophysical_window
#print axioms ruthroff_length_ceiling_and_antitone
#print axioms passive_loss_bias_stability

end UHFT.CosmicAtlasAndHardware167
