import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace UHFT.D3hQuotientMatrix

/-- Exact 4x4 mirror-even A1' quotient Laplacian Q_{A1'} = 3I_4 - Q_A
    of the 26-node C26(D3h) fullerene graph over orbits {O0, O1, O2, O3}. -/
def Q_A1_prime : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 3 else if j = 1 then -3 else 0)
    else if i = 1 then (if j = 0 then -1 else if j = 1 then 3 else if j = 2 then -2 else 0)
    else if i = 2 then (if j = 1 then -1 else if j = 2 then 2 else if j = 3 then -1 else 0)
    else (if j = 2 then -2 else if j = 3 then 2 else 0)

/-- Characteristic polynomial of Q_{A1'} evaluated at lam in R:
    det(lam I_4 - Q_{A1'}) = lam * (lam^3 - 10 * lam^2 + 30 * lam - 26). -/
theorem Q_A1_prime_charpoly (lam : ℝ) :
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - Q_A1_prime).det =
      lam * (lam ^ 3 - 10 * lam ^ 2 + 30 * lam - 26) := by
  simp (config := { decide := true }) [Q_A1_prime, Matrix.of_apply,
    Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.det_isEmpty,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  try norm_num
  ring

/-- Zero-frequency vacuum ground mode: Q_{A1'} annihilates the uniform orbit vector (1, 1, 1, 1). -/
theorem Q_A1_prime_zero_mode :
    Q_A1_prime.mulVec (fun _ => 1) = 0 := by
  ext i
  fin_cases i <;>
    simp [Q_A1_prime, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    norm_num

#print axioms Q_A1_prime_charpoly
#print axioms Q_A1_prime_zero_mode

end UHFT.D3hQuotientMatrix
