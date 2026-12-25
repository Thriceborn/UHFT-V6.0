import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

namespace UHFT.TrackIII.CorrectedBombieriWeilWallPotential20

/-- Exact confining wall kernel Φ_wall(d) = artanh(e^{-d/2}) + arctan(e^{-d/2}) for d > 0. -/
noncomputable def phiWall (d : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + Real.exp (-d / 2)) / (1 - Real.exp (-d / 2))) +
    Real.arctan (Real.exp (-d / 2))

/-- Symmetric Bombieri–Weil confining wall potential V_wall(L, u) = Φ(L/2 - u) + Φ(L/2 + u). -/
noncomputable def vWall (L u : ℝ) : ℝ :=
  phiWall (L / 2 - u) + phiWall (L / 2 + u)

/-- Corrected off-diagonal pole factor 2 cosh((u - v) / 2). -/
noncomputable def bwPoleFactor (u v : ℝ) : ℝ :=
  2 * Real.cosh ((u - v) / 2)

/-- Corrected diagonal constant term (-c₀) replacing the retired (+c₀) bug. -/
def bwConstantTerm (c0 : ℝ) : ℝ := -c0

/-- Theorem 261.1: Exponential argument e^{-d/2} is strictly positive for all d. -/
theorem phiWall_exp_pos (d : ℝ) : 0 < Real.exp (-d / 2) :=
  Real.exp_pos _

/-- Theorem 261.2: For d > 0, the wall argument satisfies e^{-d/2} < 1. -/
theorem phiWall_exp_lt_one (d : ℝ) (hd : 0 < d) : Real.exp (-d / 2) < 1 := by
  rw [Real.exp_lt_one_iff]
  linarith

/-- Theorem 261.3: Arctan contribution arctan(e^{-d/2}) is strictly positive for all d. -/
theorem phiWall_arctan_pos (d : ℝ) : 0 < Real.arctan (Real.exp (-d / 2)) := by
  rw [Real.arctan_pos]
  exact Real.exp_pos _

/-- Theorem 261.4: Artanh contribution (1/2) log((1+x)/(1-x)) is strictly positive for 0 < x < 1. -/
theorem phiWall_artanh_pos (d : ℝ) (hd : 0 < d) :
    0 < (1 / 2 : ℝ) * Real.log ((1 + Real.exp (-d / 2)) / (1 - Real.exp (-d / 2))) := by
  have hexp_pos : 0 < Real.exp (-d / 2) := phiWall_exp_pos d
  have hexp_lt : Real.exp (-d / 2) < 1 := phiWall_exp_lt_one d hd
  have hden : 0 < 1 - Real.exp (-d / 2) := by linarith
  have hratio : 1 < (1 + Real.exp (-d / 2)) / (1 - Real.exp (-d / 2)) := by
    rw [one_lt_div hden]
    linarith
  have hlog : 0 < Real.log ((1 + Real.exp (-d / 2)) / (1 - Real.exp (-d / 2))) :=
    Real.log_pos hratio
  linarith

/-- Theorem 261.5: Wall kernel Φ_wall(d) is strictly positive for all d > 0. -/
theorem phiWall_pos (d : ℝ) (hd : 0 < d) : 0 < phiWall d := by
  simp only [phiWall]
  linarith [phiWall_artanh_pos d hd, phiWall_arctan_pos d]

/-- Theorem 261.6: Exact parity symmetry V_wall(L, -u) = V_wall(L, u). -/
theorem vWall_even (L u : ℝ) : vWall L (-u) = vWall L u := by
  simp only [vWall]
  have h1 : L / 2 - -u = L / 2 + u := by ring
  have h2 : L / 2 + -u = L / 2 - u := by ring
  rw [h1, h2, add_comm]

/-- Theorem 261.7: Wall potential V_wall(L, u) > 0 across the entire interior |u| < L/2. -/
theorem vWall_pos_interior (L u : ℝ) (_ : 0 < L) (hu : |u| < L / 2) :
    0 < vWall L u := by
  rw [abs_lt] at hu
  have h1 : 0 < L / 2 - u := by linarith
  have h2 : 0 < L / 2 + u := by linarith
  simp only [vWall]
  linarith [phiWall_pos (L / 2 - u) h1, phiWall_pos (L / 2 + u) h2]

/-- Theorem 261.8: Central wall potential V_wall(L, 0) = 2 Φ_wall(L/2). -/
theorem vWall_center_eq_two_phiWall (L : ℝ) : vWall L 0 = 2 * phiWall (L / 2) := by
  simp only [vWall, sub_zero, add_zero]
  ring

/-- Theorem 261.9: Central wall potential V_wall(L, 0) > 0 for all L > 0. -/
theorem vWall_center_pos (L : ℝ) (hL : 0 < L) : 0 < vWall L 0 := by
  rw [vWall_center_eq_two_phiWall]
  have hhalf : 0 < L / 2 := by linarith
  linarith [phiWall_pos (L / 2) hhalf]

/-- Theorem 261.10: Off-diagonal pole factor satisfies 2 cosh((u-v)/2) ≥ 2. -/
theorem bwPoleFactor_ge_two (u v : ℝ) : 2 ≤ bwPoleFactor u v := by
  have hcs : Real.cosh ((u - v) / 2) ^ 2 - Real.sinh ((u - v) / 2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  have hpos : 0 < Real.cosh ((u - v) / 2) := Real.cosh_pos _
  have hc : 1 ≤ Real.cosh ((u - v) / 2) := by
    nlinarith [mul_self_nonneg (Real.sinh ((u - v) / 2))]
  simp only [bwPoleFactor]
  linarith

/-- Theorem 261.11: Off-diagonal pole factor is strictly positive everywhere. -/
theorem bwPoleFactor_pos (u v : ℝ) : 0 < bwPoleFactor u v := by
  linarith [bwPoleFactor_ge_two u v]

/-- Theorem 261.12: Off-diagonal pole factor is symmetric in (u, v). -/
theorem bwPoleFactor_symmetric (u v : ℝ) : bwPoleFactor u v = bwPoleFactor v u := by
  simp only [bwPoleFactor]
  have hneg : (u - v) / 2 = -((v - u) / 2) := by ring
  rw [hneg, Real.cosh_neg]

/-- Theorem 261.13: Diagonal pole factor equals 2 (fixing the legacy factor-of-4 bug). -/
theorem bwPoleFactor_diag_eq_two (u : ℝ) : bwPoleFactor u u = 2 := by
  simp only [bwPoleFactor, sub_self, zero_div, Real.cosh_zero]
  norm_num

/-- Theorem 261.14: Corrected diagonal pole factor 2 is strictly below legacy 4. -/
theorem bwPoleFactor_diag_lt_four (u : ℝ) : bwPoleFactor u u < 4 := by
  rw [bwPoleFactor_diag_eq_two]
  norm_num

/-- Theorem 261.15: Exact sign-flip discrepancy (+c₀) - (-c₀) = 2 c₀. -/
theorem c0_sign_flip_shift_exact (c0 : ℝ) : c0 - bwConstantTerm c0 = 2 * c0 := by
  simp only [bwConstantTerm]
  ring

/-- Theorem 261.16: Canonical +2c₀ shift magnitude ≈ +10.7444. -/
theorem c0_sign_flip_shift_canonical :
    |(5.3722 : ℝ) - bwConstantTerm 5.3722 - 10.7444| < 1e-6 := by
  norm_num [bwConstantTerm]

/-- Theorem 261.17: Retired shifted-operator artifacts (+132.98 / +7.34 / +7.72) are strictly positive. -/
theorem retired_bw_artifacts_positive :
    (0 : ℝ) < 132.976986 ∧ (0 : ℝ) < 7.335802 ∧ (0 : ℝ) < 7.722124 := by
  norm_num

/-- Theorem 261.18: Subtracting V_wall(u) > 0 strictly lowers the diagonal potential vs. omitted wall. -/
theorem vWall_lowers_diagonal (eRaw L u : ℝ) (hL : 0 < L) (hu : |u| < L / 2) :
    eRaw - vWall L u < eRaw := by
  linarith [vWall_pos_interior L u hL hu]

/-- Theorem 261.19: Pole-factor correction doubles the inverse kernel weight 1/2 = 2 · (1/4). -/
theorem bwPoleFactor_inverse_doubled (u : ℝ) :
    1 / bwPoleFactor u u = 2 * (1 / 4 : ℝ) := by
  rw [bwPoleFactor_diag_eq_two]
  norm_num

/-- Theorem 261.20: Central wall potential is strictly positive at canonical L_* = 8.621340. -/
theorem vWall_lStar_center_pos : 0 < vWall 8.621340 0 :=
  vWall_center_pos 8.621340 (by norm_num)

#print axioms phiWall_exp_pos
#print axioms phiWall_exp_lt_one
#print axioms phiWall_arctan_pos
#print axioms phiWall_artanh_pos
#print axioms phiWall_pos
#print axioms vWall_even
#print axioms vWall_pos_interior
#print axioms vWall_center_eq_two_phiWall
#print axioms vWall_center_pos
#print axioms bwPoleFactor_ge_two
#print axioms bwPoleFactor_pos
#print axioms bwPoleFactor_symmetric
#print axioms bwPoleFactor_diag_eq_two
#print axioms bwPoleFactor_diag_lt_four
#print axioms c0_sign_flip_shift_exact
#print axioms c0_sign_flip_shift_canonical
#print axioms retired_bw_artifacts_positive
#print axioms vWall_lowers_diagonal
#print axioms bwPoleFactor_inverse_doubled
#print axioms vWall_lStar_center_pos

end UHFT.TrackIII.CorrectedBombieriWeilWallPotential20
