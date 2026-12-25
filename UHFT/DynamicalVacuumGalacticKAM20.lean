import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.DynamicalVacuumGalacticKAM20

noncomputable def sequesteredLambda (Lambda_bare M_Pl eps : ℝ) : ℝ :=
  Lambda_bare * eps ^ 4 + M_Pl ^ 4 * eps ^ 8

noncomputable def chirikovOverlap (delta_omega_1 delta_omega_2 sep : ℝ) : ℝ :=
  (delta_omega_1 + delta_omega_2) / sep

noncomputable def cplDensityRatio (w_de a : ℝ) : ℝ :=
  a ^ (-(3 * (1 + w_de)))

-- 1. Sequestered vacuum energy density is strictly positive for positive M_Pl and eps > 0 (with Lambda_bare >= 0)
theorem sequestered_lambda_pos (Lambda_bare M_Pl eps : ℝ)
    (hL : 0 ≤ Lambda_bare) (hM : 0 < M_Pl) (heps : 0 < eps) :
    0 < sequesteredLambda Lambda_bare M_Pl eps := by
  unfold sequesteredLambda
  have h1 : 0 ≤ Lambda_bare * eps ^ 4 := mul_nonneg hL (pow_nonneg heps.le 4)
  have h2 : 0 < M_Pl ^ 4 * eps ^ 8 := mul_pos (pow_pos hM 4) (pow_pos heps 8)
  linarith

-- 2. Sequestered vacuum energy is strictly monotone in the suppression parameter eps > 0
theorem sequestered_lambda_monotone_eps (Lambda_bare M_Pl eps1 eps2 : ℝ)
    (hL : 0 ≤ Lambda_bare) (hM : 0 < M_Pl) (h1 : 0 < eps1) (hlt : eps1 < eps2) :
    sequesteredLambda Lambda_bare M_Pl eps1 < sequesteredLambda Lambda_bare M_Pl eps2 := by
  unfold sequesteredLambda
  have h2 : eps1 ^ 2 < eps2 ^ 2 := by nlinarith
  have h4 : eps1 ^ 4 < eps2 ^ 4 := by
    have hp1 : 0 < eps1 ^ 2 := sq_pos_of_pos h1
    nlinarith
  have h8 : eps1 ^ 8 < eps2 ^ 8 := by
    have hp1 : 0 < eps1 ^ 4 := pow_pos h1 4
    nlinarith
  have hterm1 : Lambda_bare * eps1 ^ 4 ≤ Lambda_bare * eps2 ^ 4 :=
    mul_le_mul_of_nonneg_left h4.le hL
  have hterm2 : M_Pl ^ 4 * eps1 ^ 8 < M_Pl ^ 4 * eps2 ^ 8 :=
    mul_lt_mul_of_pos_left h8 (pow_pos hM 4)
  linarith

-- 3. Chirikov resonance overlap parameter K < 1 holds whenever half-width sum is strictly below separation
theorem chirikov_kam_stability_criterion (dw1 dw2 sep : ℝ)
    (hsep : 0 < sep) (hbound : dw1 + dw2 < sep) :
    chirikovOverlap dw1 dw2 sep < 1 := by
  unfold chirikovOverlap
  exact (div_lt_one hsep).mpr hbound

-- 4. Chirikov overlap is strictly positive for positive resonance half-widths and positive separation
theorem chirikov_overlap_pos (dw1 dw2 sep : ℝ)
    (h1 : 0 < dw1) (h2 : 0 < dw2) (hsep : 0 < sep) :
    0 < chirikovOverlap dw1 dw2 sep := by
  unfold chirikovOverlap
  exact div_pos (by linarith) hsep

-- 5. Exact cosmological constant limit (w_de = -1): dark energy density ratio is identically 1 for a > 0
theorem dark_energy_lcdm_invariant (a : ℝ) (ha : 0 < a) :
    cplDensityRatio (-1) a = 1 := by
  have _ := ha
  unfold cplDensityRatio
  have hexp : -(3 * (1 + (-1 : ℝ))) = 0 := by ring
  rw [hexp, Real.rpow_zero]

-- 6. Quintessence regime (w_de > -1) strictly dilutes dark energy density for expansion a > 1
theorem dark_energy_quintessence_decay (w_de a : ℝ)
    (hw : -1 < w_de) (ha : 1 < a) :
    cplDensityRatio w_de a < 1 := by
  unfold cplDensityRatio
  have hexp : -(3 * (1 + w_de)) < 0 := by linarith
  conv_rhs => rw [← Real.rpow_zero a]
  exact Real.rpow_lt_rpow_of_exponent_lt ha hexp

-- 7. Phantom regime (w_de < -1) strictly amplifies dark energy density for expansion a > 1
theorem dark_energy_phantom_growth (w_de a : ℝ)
    (hw : w_de < -1) (ha : 1 < a) :
    1 < cplDensityRatio w_de a := by
  unfold cplDensityRatio
  have hexp : 0 < -(3 * (1 + w_de)) := by linarith
  conv_lhs => rw [← Real.rpow_zero a]
  exact Real.rpow_lt_rpow_of_exponent_lt ha hexp

-- 8. Dark energy density ratio remains strictly positive for any equation of state and a > 0
theorem cpl_density_ratio_pos (w_de a : ℝ) (ha : 0 < a) :
    0 < cplDensityRatio w_de a := by
  unfold cplDensityRatio
  exact Real.rpow_pos_of_pos ha _

-- 9. The 52:15 toroidal winding ratio is coprime (gcd(52, 15) = 1), guaranteeing single-thread closure
theorem toroidal_winding_52_15_coprime :
    Nat.Coprime 52 15 := by
  decide

-- 10. Exact equivalence for Chirikov KAM stability: K < 1 iff half-width sum < separation (sep > 0)
theorem chirikov_critical_threshold_iff (dw1 dw2 sep : ℝ) (hsep : 0 < sep) :
    chirikovOverlap dw1 dw2 sep < 1 ↔ dw1 + dw2 < sep := by
  unfold chirikovOverlap
  exact div_lt_one hsep

-- 11. Sequestered vacuum energy vanishes identically in the zero-coupling limit (eps = 0)
theorem sequestered_lambda_zero_eps_vanishes (Lambda_bare M_Pl : ℝ) :
    sequesteredLambda Lambda_bare M_Pl 0 = 0 := by
  unfold sequesteredLambda
  ring

-- 12. Sequestered vacuum energy is non-negative for all real eps when Lambda_bare >= 0 and M_Pl >= 0
theorem sequestered_lambda_nonneg (Lambda_bare M_Pl eps : ℝ)
    (hL : 0 ≤ Lambda_bare) (hM : 0 ≤ M_Pl) :
    0 ≤ sequesteredLambda Lambda_bare M_Pl eps := by
  unfold sequesteredLambda
  have h2 : 0 ≤ eps ^ 2 := sq_nonneg eps
  have h4 : 0 ≤ eps ^ 4 := by nlinarith
  have h8 : 0 ≤ eps ^ 8 := by nlinarith
  have hM4 : 0 ≤ M_Pl ^ 4 := pow_nonneg hM 4
  exact add_nonneg (mul_nonneg hL h4) (mul_nonneg hM4 h8)

-- 13. Chirikov resonance overlap decomposes linearly into individual resonance width-to-separation ratios
theorem chirikov_overlap_linear_split (dw1 dw2 sep : ℝ) :
    chirikovOverlap dw1 dw2 sep = dw1 / sep + dw2 / sep := by
  unfold chirikovOverlap
  exact add_div dw1 dw2 sep

-- 14. Multiplicative composition of CPL dark energy density across scale-factor products (a, b > 0)
theorem cpl_density_ratio_mul_scale (w_de a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    cplDensityRatio w_de (a * b) = cplDensityRatio w_de a * cplDensityRatio w_de b := by
  unfold cplDensityRatio
  exact Real.mul_rpow ha.le hb.le

-- 15. Exact Bezout identity for the 52:15 toroidal winding ratio (7 * 15 - 2 * 52 = 1)
theorem toroidal_winding_52_15_bezout :
    (7 : ℤ) * 15 - 2 * 52 = 1 := by
  norm_num

-- 16. Sequestered vacuum energy is parity-even in the suppression parameter eps
theorem sequestered_lambda_neg_eps_even (Lambda_bare M_Pl eps : ℝ) :
    sequesteredLambda Lambda_bare M_Pl (-eps) = sequesteredLambda Lambda_bare M_Pl eps := by
  unfold sequesteredLambda
  ring

-- 17. Present-epoch normalization: CPL dark energy density ratio equals 1 at scale factor a = 1
theorem cpl_density_ratio_at_one (w_de : ℝ) :
    cplDensityRatio w_de 1 = 1 := by
  unfold cplDensityRatio
  exact Real.one_rpow _

-- 18. Reciprocal scale-factor symmetry of the CPL dark energy density ratio (a > 0)
theorem cpl_density_ratio_inv_scale (w_de a : ℝ) (ha : 0 < a) :
    cplDensityRatio w_de a⁻¹ = (cplDensityRatio w_de a)⁻¹ := by
  unfold cplDensityRatio
  exact Real.inv_rpow ha.le _

-- 19. Exact Chirikov KAM frequency-margin identity for nonzero separation sep
theorem chirikov_kam_margin_identity (dw1 dw2 sep : ℝ) (hsep : sep ≠ 0) :
    sep - (dw1 + dw2) = sep * (1 - chirikovOverlap dw1 dw2 sep) := by
  unfold chirikovOverlap
  field_simp [hsep]

-- 20. 52:15 toroidal winding ratio bounds (3.46 < 52/15 < 3.47) and unit GCD
theorem toroidal_winding_52_15_ratio_bounds :
    let q : ℝ := 52 / 15
    (3.46 : ℝ) < q ∧ q < 3.47 ∧ Nat.gcd 52 15 = 1 := by
  intro q
  dsimp only [q]
  refine ⟨by norm_num, by norm_num, by decide⟩

#print axioms sequestered_lambda_pos
#print axioms sequestered_lambda_monotone_eps
#print axioms chirikov_kam_stability_criterion
#print axioms chirikov_overlap_pos
#print axioms dark_energy_lcdm_invariant
#print axioms dark_energy_quintessence_decay
#print axioms dark_energy_phantom_growth
#print axioms cpl_density_ratio_pos
#print axioms toroidal_winding_52_15_coprime
#print axioms chirikov_critical_threshold_iff
#print axioms sequestered_lambda_zero_eps_vanishes
#print axioms sequestered_lambda_nonneg
#print axioms chirikov_overlap_linear_split
#print axioms cpl_density_ratio_mul_scale
#print axioms toroidal_winding_52_15_bezout
#print axioms sequestered_lambda_neg_eps_even
#print axioms cpl_density_ratio_at_one
#print axioms cpl_density_ratio_inv_scale
#print axioms chirikov_kam_margin_identity
#print axioms toroidal_winding_52_15_ratio_bounds

end UHFT.DynamicalVacuumGalacticKAM20
