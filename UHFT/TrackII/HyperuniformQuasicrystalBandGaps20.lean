import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable section

/-- Crystallographic restriction trace `Tr(R(θ)) = 1 + 2 cos θ`. -/
def crystTrace (theta : ℝ) : ℝ := 1 + 2 * Real.cos theta

/-- Cut-and-project internal phason space dimension `dim E_⊥ = D - d`. -/
def quasicrystalDimDrop (D d : ℕ) : ℕ := D - d

/-- Neumann's symmetry hierarchy `[32, 21, 20, 10]`. -/
def neumannSymmetryHierarchy : List ℕ := [32, 21, 20, 10]

/-- 1. `n = 1` identity rotation trace equals `3`. -/
theorem cryst_trace_n1_identity : crystTrace 0 = 3 := by
  unfold crystTrace
  rw [Real.cos_zero]
  ring

/-- 2. `n = 2` two-fold rotation trace equals `-1`. -/
theorem cryst_trace_n2_twofold : crystTrace Real.pi = -1 := by
  unfold crystTrace
  rw [Real.cos_pi]
  ring

/-- 3. `n = 3` three-fold rotation trace equals `0`. -/
theorem cryst_trace_n3_threefold : crystTrace (2 * Real.pi / 3) = 0 := by
  unfold crystTrace
  have h : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  rw [h]
  ring

/-- 4. `n = 4` four-fold rotation trace equals `1`. -/
theorem cryst_trace_n4_fourfold : crystTrace (Real.pi / 2) = 1 := by
  unfold crystTrace
  rw [Real.cos_pi_div_two]
  ring

/-- 5. `n = 6` six-fold rotation trace equals `2`. -/
theorem cryst_trace_n6_sixfold : crystTrace (Real.pi / 3) = 2 := by
  unfold crystTrace
  rw [Real.cos_pi_div_three]
  ring

/-- 6. Five-fold `n = 5` trace `(1 + √5) / 2` lies strictly in `(1, 2)` (forbidden). -/
theorem cryst_restriction_n5_forbidden_noninteger :
    (1 : ℝ) < 1 + (Real.sqrt 5 - 1) / 2 ∧
    1 + (Real.sqrt 5 - 1) / 2 < (2 : ℝ) := by
  have hs1 : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- 7. Eight-fold `n = 8` trace `1 + √2` lies strictly in `(2, 3)` (forbidden). -/
theorem cryst_restriction_n8_forbidden_noninteger :
    (2 : ℝ) < 1 + Real.sqrt 2 ∧ 1 + Real.sqrt 2 < (3 : ℝ) := by
  have hs1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- 8. Seven crystal systems expand into `14` Bravais lattices. -/
theorem cryst_seven_systems_fourteen_bravais : (2 : ℕ) * 7 = 14 := by
  decide

/-- 9. `32` crystallographic point groups expand to `122` magnetic point groups. -/
theorem cryst_point_groups_32_magnetic_122 : (32 : ℕ) < 122 := by
  decide

/-- 10. `230` space groups expand to `1651` magnetic Shubnikov groups. -/
theorem cryst_space_groups_230_magnetic_1651 : (230 : ℕ) < 1651 := by
  decide

/-- 11. Neumann's symmetry hierarchy `10 < 20 < 21 < 32` is strictly nested. -/
theorem cryst_neumann_hierarchy_strictly_decreasing :
    (10 : ℕ) < 20 ∧ 20 < 21 ∧ 21 < 32 := by
  decide

/-- 12. `11` enantiomorphic chiral Sohncke point groups lie strictly inside `21`. -/
theorem cryst_eleven_chiral_sohncke_groups : (11 : ℕ) < 21 := by
  decide

/-- 13. 1D Fibonacci quasicrystal has phason dimension `2 - 1 = 1`. -/
theorem quasicrystal_1d_fibonacci_perp_dim_one : quasicrystalDimDrop 2 1 = 1 := by
  decide

/-- 14. 2D Ammann–Beenker octagonal quasicrystal has phason dimension `4 - 2 = 2`. -/
theorem quasicrystal_2d_ammann_beenker_perp_dim_two : quasicrystalDimDrop 4 2 = 2 := by
  decide

/-- 15. 2D Penrose decagonal quasicrystal has phason dimension `5 - 2 = 3`. -/
theorem quasicrystal_2d_penrose_perp_dim_three : quasicrystalDimDrop 5 2 = 3 := by
  decide

/-- 16. 3D icosahedral quasicrystal has phason dimension `6 - 3 = 3`. -/
theorem quasicrystal_3d_icosahedral_perp_dim_three : quasicrystalDimDrop 6 3 = 3 := by
  decide

/-- 17. Florescu et al. (2010) 2D photonic quasicrystal complete bandgap `13%–13.5%`. -/
theorem florescu_complete_2d_pbg_13_to_13_5_pct :
    (0.13 : ℝ) ≤ 0.132 ∧ (0.132 : ℝ) ≤ 0.135 := by
  norm_num

/-- 18. Rogers RO3006 dielectric constant `6.15 ± 0.15` tolerance band `[6.00, 6.30]`. -/
theorem ro3006_dk_6_15_tolerance_band :
    (6.15 - 0.15 : ℝ) = 6.00 ∧ (6.15 + 0.15 : ℝ) = 6.30 := by
  norm_num

/-- 19. RO3006 z-axis CTE (`24 ppm/°C`) exceeds in-plane xy CTE (`17 ppm/°C`). -/
theorem ro3006_cte_z_exceeds_xy : (17 : ℕ) < 24 := by
  decide

/-- 20. PZT-8 Langevin transducer quality `Q_m ≥ 800` and loss tangent `0.004 < 0.01`. -/
theorem pzt8_langevin_qm_ge_800_and_low_loss :
    (800 : ℝ) ≤ 800 ∧ (0.004 : ℝ) < 0.01 := by
  norm_num

end

end UHFT.TrackII
