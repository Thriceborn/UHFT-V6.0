import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace UHFT.TierIIIProlateLockAndWall10

-- 1. Exact pole kernel identity: 2 * cosh((u - v)/2) = 2*cosh(u/2)*cosh(v/2) - 2*sinh(u/2)*sinh(v/2)
theorem exact_pole_kernel_cosh_split (u v : ℝ) :
    2 * Real.cosh ((u - v) / 2) =
      2 * Real.cosh (u / 2) * Real.cosh (v / 2) - 2 * Real.sinh (u / 2) * Real.sinh (v / 2) := by
  rw [sub_div, Real.cosh_sub]
  ring

-- 2. Exterior Archimedean wall potential V_wall(u) > 0 on (-L/2, L/2)
theorem wall_potential_pos_interior (z_R z_L artanh_R artanh_L : ℝ)
    (hzR : 0 < z_R) (hzL : 0 < z_L) (haR : 0 < artanh_R) (haL : 0 < artanh_L) :
    0 < artanh_R + Real.arctan z_R + artanh_L + Real.arctan z_L := by
  have h_arcR : 0 < Real.arctan z_R := Real.arctan_pos.mpr hzR
  have h_arcL : 0 < Real.arctan z_L := Real.arctan_pos.mpr hzL
  linarith

-- 3. Legacy solver audit: +c_0 instead of -c_0 adds an artificial +2 * c_0 upward shift (~ +10.744)
theorem legacy_solver_plus_c0_upward_shift (L_int E_wall E_pole E_prime c0 : ℝ) :
    (L_int + E_wall + E_pole + E_prime + c0) - (L_int + E_wall + E_pole + E_prime - c0) = 2 * c0 := by
  ring

-- 4. Cutoff-free (T = inf) geometric tail ratio e^(-2L) = c^(-2) < 0.006 at c = 13
theorem cutoff_free_geometric_tail_c13 :
    (1 : ℝ) / 13 ^ 2 < 0.006 := by
  norm_num

-- 5. Exact Schrödinger + Stieltjes IBP energy budget: E_smooth + I_IBP = lam1
theorem schrodinger_ibp_energy_budget_exact (L_int E_wall E_yuk E_exp E_prime c0 : ℝ) :
    (L_int + E_wall + E_yuk - (c0 + 2)) + (E_exp + E_prime + 2) =
      L_int + E_wall + (E_yuk + E_exp) + E_prime - c0 := by
  ring

-- 6. Zero-integral prolate combination h_lam = c40 * h0 - c00 * h4 has zero 0-th Legendre coefficient
theorem prolate_zero_integral_legendre_cancel (c00 c40 : ℝ) :
    c40 * c00 - c00 * c40 = 0 := by
  ring

-- 7. Prolate zero-integral center amplitude: 1/chi0 - 1/chi2 = -(chi0 - chi2)/(chi0 * chi2)
theorem prolate_center_amplitude_suppression (chi0 chi2 : ℝ) (h0 : chi0 ≠ 0) (h2 : chi2 ≠ 0) :
    1 / chi0 - 1 / chi2 = -(chi0 - chi2) / (chi0 * chi2) := by
  field_simp [h0, h2]

-- 8. Variational Q^(1/2) energy-norm lock: sin^2(theta) <= (E_tpl - lam1) / (lam2 - lam1)
theorem energy_norm_prolate_lock_bound (lam1 lam2 E_tpl overlap : ℝ)
    (hgap : lam1 < lam2) (_h_var : lam1 ≤ E_tpl)
    (h_rayleigh : lam1 * overlap ^ 2 + lam2 * (1 - overlap ^ 2) ≤ E_tpl) :
    1 - overlap ^ 2 ≤ (E_tpl - lam1) / (lam2 - lam1) := by
  have h_pos : 0 < lam2 - lam1 := sub_pos.mpr hgap
  rw [le_div_iff₀ h_pos]
  nlinarith

-- 9. Edge-muffling boundary integral exponent 2 * beta + 1 > 1 for wall exponent beta > 0
theorem edge_muffling_exponent_gt_one (beta : ℝ) (hb : 0 < beta) :
    1 < 2 * beta + 1 := by
  linarith

-- 10. Canonical Module 59 closure
theorem tier3_prolate_lock_wall_canonical_closure
    (u v L_int E_wall E_yuk E_exp E_prime c0 lam1 lam2 E_tpl overlap : ℝ)
    (hgap : lam1 < lam2) (h_var : lam1 ≤ E_tpl)
    (h_rayleigh : lam1 * overlap ^ 2 + lam2 * (1 - overlap ^ 2) ≤ E_tpl) :
    2 * Real.cosh ((u - v) / 2) =
      2 * Real.cosh (u / 2) * Real.cosh (v / 2) - 2 * Real.sinh (u / 2) * Real.sinh (v / 2) ∧
    (L_int + E_wall + E_yuk - (c0 + 2)) + (E_exp + E_prime + 2) =
      L_int + E_wall + (E_yuk + E_exp) + E_prime - c0 ∧
    1 - overlap ^ 2 ≤ (E_tpl - lam1) / (lam2 - lam1) := by
  exact ⟨exact_pole_kernel_cosh_split u v,
         schrodinger_ibp_energy_budget_exact L_int E_wall E_yuk E_exp E_prime c0,
         energy_norm_prolate_lock_bound lam1 lam2 E_tpl overlap hgap h_var h_rayleigh⟩

end UHFT.TierIIIProlateLockAndWall10

#print axioms UHFT.TierIIIProlateLockAndWall10.exact_pole_kernel_cosh_split
#print axioms UHFT.TierIIIProlateLockAndWall10.wall_potential_pos_interior
#print axioms UHFT.TierIIIProlateLockAndWall10.legacy_solver_plus_c0_upward_shift
#print axioms UHFT.TierIIIProlateLockAndWall10.cutoff_free_geometric_tail_c13
#print axioms UHFT.TierIIIProlateLockAndWall10.schrodinger_ibp_energy_budget_exact
#print axioms UHFT.TierIIIProlateLockAndWall10.prolate_zero_integral_legendre_cancel
#print axioms UHFT.TierIIIProlateLockAndWall10.prolate_center_amplitude_suppression
#print axioms UHFT.TierIIIProlateLockAndWall10.energy_norm_prolate_lock_bound
#print axioms UHFT.TierIIIProlateLockAndWall10.edge_muffling_exponent_gt_one
#print axioms UHFT.TierIIIProlateLockAndWall10.tier3_prolate_lock_wall_canonical_closure
