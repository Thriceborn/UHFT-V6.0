import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# UHFT Track 2: Twin-Top pNGB Higgs Naturalness & MMS25 Coupling Bounds
Formalizes McCullough–Menkara–Salvioni (2025, arXiv:2505.06052) MCHM5 Higgs
coupling shifts as a function of misalignment `xi = v^2 / f^2` (`0 < xi < 1`):
- `kappa_V(xi) = sqrt(1 - xi)`
- `kappa_f(xi) = (1 - 2*xi) / sqrt(1 - xi)`
Proves strict vector suppression, strictly stronger fermion suppression (`kappa_f < kappa_V`),
and the tuning bound `Delta_BG = 2 / xi > 200` at the UHFT twin-top scale `f = 2568.74 GeV`.
-/

namespace UHFT.TwinTopNaturalnessMMS25

/-- Vector boson Higgs coupling modifier `kappa_V = sqrt(1 - xi)` in MCHM5. -/
noncomputable def kappaV (xi : ℝ) : ℝ := Real.sqrt (1 - xi)

/-- Fermion Higgs coupling modifier `kappa_f = (1 - 2 * xi) / sqrt(1 - xi)` in MCHM5. -/
noncomputable def kappaF (xi : ℝ) : ℝ := (1 - 2 * xi) / Real.sqrt (1 - xi)

/-- For any nonzero misalignment `0 < xi < 1`, vector Higgs couplings are strictly
    suppressed: `kappaV xi < 1` (i.e. `delta h_VV < 0`). -/
theorem mchm5_vector_coupling_suppressed
    (xi : ℝ) (hxi0 : 0 < xi) (hxi1 : xi < 1) :
    kappaV xi < 1 := by
  unfold kappaV
  rw [Real.sqrt_lt' (by norm_num)]
  linarith

/-- Exact algebraic relation between fermion and vector coupling modifiers in MCHM5:
    `kappaF xi - kappaV xi = -xi / sqrt(1 - xi) < 0` for all `0 < xi < 1`,
    so fermion suppression is strictly larger in magnitude than vector suppression. -/
theorem mchm5_fermion_more_suppressed_than_vector
    (xi : ℝ) (hxi0 : 0 < xi) (hxi1 : xi < 1) :
    kappaF xi - kappaV xi = -xi / Real.sqrt (1 - xi) ∧ kappaF xi < kappaV xi := by
  have hpos : 0 < 1 - xi := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - xi) := Real.sqrt_pos.mpr hpos
  have hsq_sq : Real.sqrt (1 - xi) * Real.sqrt (1 - xi) = 1 - xi :=
    Real.mul_self_sqrt hpos.le
  have hdiff : kappaF xi - kappaV xi = -xi / Real.sqrt (1 - xi) := by
    unfold kappaF kappaV
    field_simp [hsq_pos.ne']
    nlinarith [hsq_sq]
  refine ⟨hdiff, ?_⟩
  have hneg : -xi / Real.sqrt (1 - xi) < 0 := div_neg_of_neg_of_pos (by linarith) hsq_pos
  linarith

/-- UHFT twin-top misalignment `xi = (246.22 / 2568.74)^2 < 0.01`,
    guaranteeing Barbieri–Giudice tuning `2 / xi > 200` and `|kappaV^2 - 1| = xi < 0.01`. -/
theorem uhft_twintop_misalignment_below_one_percent
    (v f xi : ℝ)
    (hv : v = 246.22)
    (hf : f = 2568.74)
    (hxi : xi = (v / f) ^ 2) :
    0 < xi ∧ xi < 0.01 ∧ 200 < 2 / xi := by
  rw [hxi, hv, hf]
  refine ⟨by positivity, by norm_num, by norm_num⟩

#print axioms mchm5_vector_coupling_suppressed
#print axioms mchm5_fermion_more_suppressed_than_vector
#print axioms uhft_twintop_misalignment_below_one_percent

end UHFT.TwinTopNaturalnessMMS25
