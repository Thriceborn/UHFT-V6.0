import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace UHFT.Horizons

/-- 3-regular Ramanujan spectral window bounds: λ_min = 3 - 2√2, λ_max = 3 + 2√2. -/
noncomputable def ramanujanMin3 : ℝ := 3 - 2 * Real.sqrt 2
noncomputable def ramanujanMax3 : ℝ := 3 + 2 * Real.sqrt 2

/-- C26(D3h) A2'' characteristic polynomial P(ν) = ν³ - 8ν² + 16ν - 6. -/
def c26CharPoly (ν : ℝ) : ℝ := ν ^ 3 - 8 * ν ^ 2 + 16 * ν - 6

/-- Physical Bombieri–Weil cutoff L_*(ν₁) = 4π / (3ν₁). -/
noncomputable def bombieriWeilCutoff (ν₁ : ℝ) : ℝ := 4 * Real.pi / (3 * ν₁)

/-- 1. Ramanujan window containment for C26(D3h):
       Every ν₁ ∈ (0.48586307, 0.48586308) and the UV ceiling ν_max = 4 + √2
       lie strictly inside (3 - 2√2, 3 + 2√2). -/
theorem c26_inside_ramanujan_horizon {ν₁ : ℝ}
    (hlo : (0.48586307 : ℝ) < ν₁) (hhi : ν₁ < (0.48586308 : ℝ)) :
    ramanujanMin3 < ν₁ ∧ ν₁ < ramanujanMax3 ∧
    ramanujanMin3 < 4 + Real.sqrt 2 ∧ 4 + Real.sqrt 2 < ramanujanMax3 := by
  have hs2_lo : (1.4142 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_hi : Real.sqrt 2 < (1.4143 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold ramanujanMin3 ramanujanMax3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- 2. L184 dual-hub Ramanujan confinement fraction: 161 / 183 > 0.879 (88.0%). -/
theorem l184_ramanujan_confinement_fraction :
    (0.879 : ℝ) < (161 : ℝ) / 183 ∧ (161 : ℝ) / 183 < (0.880 : ℝ) := by
  norm_num

/-- 3. Δ₁⁰ algebraic root isolation: P(0.48586307) < 0 < P(0.48586308)
       certifies unique sign change on [0.48586307, 0.48586308]. -/
theorem c26_nu1_algebraic_sign_change :
    c26CharPoly 0.48586307 < 0 ∧ 0 < c26CharPoly 0.48586308 := by
  unfold c26CharPoly
  norm_num

/-- 4. Tier III cutoff bracket: ν₁ ∈ (0.48586307, 0.48586308) pins
       L_* = 4π / (3ν₁) strictly inside (8.621, 8.622). -/
theorem bombieri_weil_Lstar_bracket {ν₁ : ℝ}
    (hlo : (0.48586307 : ℝ) < ν₁) (hhi : ν₁ < (0.48586308 : ℝ)) :
    (8.621 : ℝ) < bombieriWeilCutoff ν₁ ∧ bombieriWeilCutoff ν₁ < (8.622 : ℝ) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have h3nu : 0 < 3 * ν₁ := by linarith
  unfold bombieriWeilCutoff
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ h3nu]
    nlinarith
  · rw [div_lt_iff₀ h3nu]
    nlinarith

#print axioms c26_inside_ramanujan_horizon
#print axioms l184_ramanujan_confinement_fraction
#print axioms c26_nu1_algebraic_sign_change
#print axioms bombieri_weil_Lstar_bracket

end UHFT.Horizons
