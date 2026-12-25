import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace UHFT.Horizons

/-- Kerr outer and inner event horizon radii r₊, r₋ for mass M and spin a (G = c = 1). -/
noncomputable def kerrOuterHorizon (M a : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)
noncomputable def kerrInnerHorizon (M a : ℝ) : ℝ := M - Real.sqrt (M ^ 2 - a ^ 2)

/-- Tortoise-coordinate cavity round-trip echo delay Δt for surface offset ε ∈ (0, 2M). -/
noncomputable def kerrEchoDelay (M a ε : ℝ) : ℝ :=
  -(4 * M * kerrOuterHorizon M a / (kerrOuterHorizon M a - kerrInnerHorizon M a)) *
    Real.log (ε / (2 * M))

/-- Equatorial proper radial distance d_s from the would-be horizon at offset ε > 0. -/
noncomputable def kerrProperDistance (M a ε : ℝ) : ℝ :=
  2 * kerrOuterHorizon M a * Real.sqrt (ε / (kerrOuterHorizon M a - kerrInnerHorizon M a))

/-- 1. Sub-extremal Kerr horizon ordering: 0 < a < M → r₋ < M < r₊ < 2M. -/
theorem kerr_horizon_ordering {M a : ℝ} (ha0 : 0 < a) (haM : a < M) :
    kerrInnerHorizon M a < M ∧ M < kerrOuterHorizon M a ∧ kerrOuterHorizon M a < 2 * M := by
  have hM : 0 < M := lt_trans ha0 haM
  have hs_pos : 0 < Real.sqrt (M ^ 2 - a ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith)
  have hs_lt : Real.sqrt (M ^ 2 - a ^ 2) < M :=
    (Real.sqrt_lt' hM).mpr (by nlinarith)
  unfold kerrInnerHorizon kerrOuterHorizon
  exact ⟨by linarith, by linarith, by linarith⟩

/-- 2. Positivity of echo delay Δt > 0 and proper distance d_s > 0 for 0 < ε < 2M. -/
theorem kerr_echo_delay_and_distance_pos {M a ε : ℝ}
    (ha0 : 0 < a) (haM : a < M) (hε0 : 0 < ε) (hεM : ε < 2 * M) :
    0 < kerrEchoDelay M a ε ∧ 0 < kerrProperDistance M a ε := by
  have hord := kerr_horizon_ordering ha0 haM
  have hM : 0 < M := lt_trans ha0 haM
  have hrp_pos : 0 < kerrOuterHorizon M a := by linarith [hord.2.1]
  have hdiff_pos : 0 < kerrOuterHorizon M a - kerrInnerHorizon M a := by
    linarith [hord.1, hord.2.1]
  have hfrac_pos : 0 < 4 * M * kerrOuterHorizon M a / (kerrOuterHorizon M a - kerrInnerHorizon M a) :=
    div_pos (by positivity) hdiff_pos
  have hlog_neg : Real.log (ε / (2 * M)) < 0 :=
    Real.log_neg (div_pos hε0 (by linarith)) ((div_lt_one (by linarith)).mpr hεM)
  have hdelay : 0 < kerrEchoDelay M a ε := by
    unfold kerrEchoDelay
    nlinarith
  have hdist : 0 < kerrProperDistance M a ε := by
    unfold kerrProperDistance
    have hsq : 0 < Real.sqrt (ε / (kerrOuterHorizon M a - kerrInnerHorizon M a)) :=
      Real.sqrt_pos.mpr (div_pos hε0 hdiff_pos)
    positivity
  exact ⟨hdelay, hdist⟩

/-- 3. Barrier flux conservation & ECO superradiant cavity stability:
       If |R_BH|² + Γ = 1 and |R_s * R_BH| < 1, then |R_s|² * (1 - Γ) < 1. -/
theorem eco_cavity_stability_bound {R_s R_BH Γ : ℝ}
    (hflux : R_BH ^ 2 + Γ = 1) (hstab : |R_s * R_BH| < 1) :
    R_s ^ 2 * (1 - Γ) < 1 := by
  have h1G : 1 - Γ = R_BH ^ 2 := by linarith
  have habs := abs_lt.mp hstab
  have hsq : (R_s * R_BH) ^ 2 < 1 := by nlinarith [habs.1, habs.2]
  rw [h1G]
  linarith [show R_s ^ 2 * R_BH ^ 2 = (R_s * R_BH) ^ 2 by ring]

/-- 4. GW250114 empirical reflected energy bound: |R_s| < 0.059 → |R_s|² < 0.0035 < 0.004. -/
theorem gw250114_reflected_energy_bound {R_s : ℝ} (hRs : |R_s| < 0.059) :
    R_s ^ 2 < (0.0035 : ℝ) ∧ R_s ^ 2 < (0.004 : ℝ) := by
  have habs := abs_lt.mp hRs
  have hsq : R_s ^ 2 < (0.059 : ℝ) ^ 2 := by nlinarith [habs.1, habs.2]
  exact ⟨by linarith, by linarith⟩

/-- 5. QES island strict exterior offset: adding a positive Adelic shift δ_QES > 0
       keeps r_QES strictly outside the outer Kerr horizon r₊. -/
theorem qes_island_outside_kerr_horizon {M a δ_QES : ℝ} (hδ : 0 < δ_QES) :
    kerrOuterHorizon M a < kerrOuterHorizon M a + δ_QES := by
  linarith

#print axioms kerr_horizon_ordering
#print axioms kerr_echo_delay_and_distance_pos
#print axioms eco_cavity_stability_bound
#print axioms gw250114_reflected_energy_bound
#print axioms qes_island_outside_kerr_horizon

end UHFT.Horizons
