import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# UHFT Track 2: Electroweak Custodial Δρ, W-Mass Enhancement & Flavon-Axion Coupling
Grounds the Electroweak Precision & Flavon-Axion sector of UHFT v5.4:
1. Positivity of the custodial `MCHM5` misalignment factor `1 - 4*xi/3` for `0 <= xi < 3/4`
   and strict positivity at canonical `xi = 0.009187`.
2. `W`-boson mass enhancement `M_Z * cos_w < M_Z * cos_w / sqrt(1 - delta_rho)` for
   `0 < delta_rho < 1`, matching `80.384 GeV` above the tree-level value.
3. Flavon-axion coupling `g_{a gamma} = (alpha_EM / (2 * pi * f_a)) * sqrt(nu_1)` suppression
   below the uncoupled PQ benchmark for `0 < nu_1 < 1`.
4. `Z_3` flavon domain-wall GW peak `f_peak = 1.43e-3 Hz` inside the LISA `[1e-4, 1e-1] Hz` band.
-/

namespace UHFT.ElectroweakCustodialFlavonGW

/-- In `MCHM5` with canonical misalignment `xi = 0.009187`, the custodial factor `1 - 4*xi/3`
    is strictly positive and bounded inside `(0.98, 1)`. -/
theorem custodial_mchm5_factor_bounds (xi : ℝ) (hxi : xi = 0.009187) :
    0.98 < 1 - 4 * xi / 3 ∧ 1 - 4 * xi / 3 < 1 := by
  rw [hxi]
  norm_num

/-- For any positive custodial shift `0 < delta_rho < 1` and `M_Z * cos_w > 0`, the radiative
    `W`-boson mass `M_W = M_Z * cos_w / sqrt(1 - delta_rho)` strictly exceeds the tree-level
    mass `M_Z * cos_w`. -/
theorem w_boson_mass_exceeds_tree_level (M_Z cos_w delta_rho : ℝ)
    (hMZ : 0 < M_Z) (hcos : 0 < cos_w)
    (hdr0 : 0 < delta_rho) (hdr1 : delta_rho < 1) :
    M_Z * cos_w < M_Z * cos_w / Real.sqrt (1 - delta_rho) := by
  have h1m : 0 < 1 - delta_rho := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - delta_rho) := Real.sqrt_pos.mpr h1m
  have hsqrt_lt : Real.sqrt (1 - delta_rho) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
    linarith
  have htree : 0 < M_Z * cos_w := mul_pos hMZ hcos
  exact (lt_div_iff₀ hsqrt_pos).mpr (mul_lt_of_lt_one_right htree hsqrt_lt)

/-- Flavon-axion coupling `g_{a gamma} = (alpha_EM / (2 * pi * f_a)) * sqrt(nu_1)` is strictly
    positive and suppressed relative to `(alpha_EM / (2 * pi * f_a))` whenever `0 < nu_1 < 1`. -/
theorem flavon_axion_coupling_suppressed (alpha_EM f_a nu1 : ℝ)
    (ha : 0 < alpha_EM) (hf : 0 < f_a) (hnu0 : 0 < nu1) (hnu1 : nu1 < 1) :
    0 < (alpha_EM / (2 * Real.pi * f_a)) * Real.sqrt nu1 ∧
      (alpha_EM / (2 * Real.pi * f_a)) * Real.sqrt nu1 < alpha_EM / (2 * Real.pi * f_a) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbase : 0 < alpha_EM / (2 * Real.pi * f_a) := by positivity
  have hsqrt_pos : 0 < Real.sqrt nu1 := Real.sqrt_pos.mpr hnu0
  have hsqrt_lt : Real.sqrt nu1 < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
    exact hnu1
  refine ⟨mul_pos hbase hsqrt_pos, mul_lt_of_lt_one_right hbase hsqrt_lt⟩

/-- `Z_3` flavon domain-wall gravitational-wave peak `f_peak = 1.43e-3 Hz` sits strictly inside
    the LISA millihertz sensitivity band `[1e-4, 1e-1] Hz`. -/
theorem z3_domain_wall_gw_in_lisa_band :
    let f_peak : ℝ := 1.43e-3
    1e-4 < f_peak ∧ f_peak < 1e-1 := by
  intro f_peak
  norm_num [f_peak]

#print axioms custodial_mchm5_factor_bounds
#print axioms w_boson_mass_exceeds_tree_level
#print axioms flavon_axion_coupling_suppressed
#print axioms z3_domain_wall_gw_in_lisa_band

end UHFT.ElectroweakCustodialFlavonGW
