import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace UHFT.Horizons

/-- Continuous Adelic scale index n_eff(L) = ln(L / ℓ_*) / ln(α_scale). -/
noncomputable def continuousAdelicIndex (L ell_star alpha_scale : ℝ) : ℝ :=
  Real.log (L / ell_star) / Real.log alpha_scale

/-- 1. Strict monotonicity of the continuous horizon index n_eff(L) for α_scale > 1, ℓ_* > 0. -/
theorem continuous_adelic_index_strict_mono {ell_star alpha_scale L₁ L₂ : ℝ}
    (hell : 0 < ell_star) (halpha : 1 < alpha_scale) (hL1 : 0 < L₁) (hL12 : L₁ < L₂) :
    continuousAdelicIndex L₁ ell_star alpha_scale <
      continuousAdelicIndex L₂ ell_star alpha_scale := by
  unfold continuousAdelicIndex
  have hlog_a : 0 < Real.log alpha_scale := Real.log_pos halpha
  have hdiv : L₁ / ell_star < L₂ / ell_star := div_lt_div_of_pos_right hL12 hell
  have hlog_num : Real.log (L₁ / ell_star) < Real.log (L₂ / ell_star) :=
    Real.log_lt_log (div_pos hL1 hell) hdiv
  exact div_lt_div_of_pos_right hlog_num hlog_a

/-- 2. Exact scale-multiplier identity: scaling L by α_scale shifts n_eff by +1. -/
theorem continuous_adelic_index_step {L ell_star alpha_scale : ℝ}
    (hell : 0 < ell_star) (halpha : 1 < alpha_scale) (hL : 0 < L) :
    continuousAdelicIndex (alpha_scale * L) ell_star alpha_scale =
      continuousAdelicIndex L ell_star alpha_scale + 1 := by
  unfold continuousAdelicIndex
  have hlog_a : Real.log alpha_scale ≠ 0 := (Real.log_pos halpha).ne'
  have ha_ne : alpha_scale ≠ 0 := by linarith
  have hdiv_ne : L / ell_star ≠ 0 := (div_pos hL hell).ne'
  rw [show alpha_scale * L / ell_star = alpha_scale * (L / ell_star) by ring]
  rw [Real.log_mul ha_ne hdiv_ne]
  field_simp [hlog_a]
  ring

/-- 3. Cosmological horizon ordering:
       BAO r_d (4.539e26 cm) < Hubble R_H (1.313e28 cm) < CMB (4.399e28 cm) < 81.6 Gly (7.72e28 cm)
       implies strict monotonic ordering of their n_eff indices. -/
theorem cosmic_horizon_ladder_ordering {ell_star alpha_scale : ℝ}
    (hell : 0 < ell_star) (halpha : 1 < alpha_scale) :
    continuousAdelicIndex 4.539e26 ell_star alpha_scale <
      continuousAdelicIndex 1.313e28 ell_star alpha_scale ∧
    continuousAdelicIndex 1.313e28 ell_star alpha_scale <
      continuousAdelicIndex 4.399e28 ell_star alpha_scale ∧
    continuousAdelicIndex 4.399e28 ell_star alpha_scale <
      continuousAdelicIndex 7.72e28 ell_star alpha_scale := by
  refine ⟨?_, ?_, ?_⟩
  · exact continuous_adelic_index_strict_mono hell halpha (by norm_num) (by norm_num)
  · exact continuous_adelic_index_strict_mono hell halpha (by norm_num) (by norm_num)
  · exact continuous_adelic_index_strict_mono hell halpha (by norm_num) (by norm_num)

/-- 4. Kaloper–Padilla galactic black hole 4-volume subleading bound:
       If ρ_BH ≤ 0.1 * ρ_now and 0 < a₀ ≤ a_max, then ρ_BH * (a₀ / a_max)^3 ≤ 0.1 * ρ_now. -/
theorem kaloper_padilla_bh_subleading {ρ_BH ρ_now a₀ a_max : ℝ}
    (hρ0 : 0 ≤ ρ_BH) (hρ : ρ_BH ≤ (1 / 10 : ℝ) * ρ_now)
    (ha0 : 0 < a₀) (ha : a₀ ≤ a_max) :
    ρ_BH * (a₀ / a_max) ^ 3 ≤ (1 / 10 : ℝ) * ρ_now := by
  have hmax : 0 < a_max := lt_of_lt_of_le ha0 ha
  have hdiv0 : 0 ≤ a₀ / a_max := by positivity
  have hdiv1 : a₀ / a_max ≤ 1 := (div_le_one hmax).mpr ha
  have hsq : (a₀ / a_max) ^ 2 ≤ 1 := by nlinarith
  have hcub : (a₀ / a_max) ^ 3 ≤ 1 := by nlinarith
  have hmul : ρ_BH * (a₀ / a_max) ^ 3 ≤ ρ_BH := by nlinarith
  linarith

#print axioms continuous_adelic_index_strict_mono
#print axioms continuous_adelic_index_step
#print axioms cosmic_horizon_ladder_ordering
#print axioms kaloper_padilla_bh_subleading

end UHFT.Horizons
