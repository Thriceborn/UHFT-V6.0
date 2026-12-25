import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# UHFT Deep Continuum Frontier 1A: Curved-Space Gevrey-1 Duhamel Commutator Bound
Replaces the placeholder `_h_spectral_domain : True` with an explicit inductive
operator-norm bound on iterated commutators `ad_A^k(X)` and factorial cancellation
for the Duhamel series remainder.
-/

namespace UHFT.DeepContinuumFrontiers

/-- Iterated commutator (adjoint action) ad_A^k(X) in a ring R:
    ad_A^0(X) = X, ad_A^(k+1)(X) = A * ad_A^k(X) - ad_A^k(X) * A. -/
def adIter {R : Type*} [Ring R] (A X : R) : ℕ → R
  | 0 => X
  | k + 1 => A * adIter A X k - adIter A X k * A

/--
FRONTIER 1A (Gevrey-1 Iterated Commutator Operator-Norm Bound):
For any ring R equipped with a non-negative operator norm `op_norm : R → ℝ`,
if each curved-space commutator step at depth `k` satisfies the linear-in-k growth bound
`op_norm (A * Y - Y * A) ≤ (k + 1) * C * Lam_curv^2 * op_norm Y`, then by induction:
`op_norm (adIter A X k) ≤ C^k * (k!) * Lam_curv^(2*k) * op_norm X`.
-/
theorem curved_space_gevrey1_operator_norm_bound
    {R : Type*} [Ring R] (op_norm : R → ℝ)
    (A X : R) (C Lam_curv : ℝ)
    (hC : 0 ≤ C) (hL : 0 ≤ Lam_curv)
    (h_step : ∀ (k : ℕ) (Y : R),
      op_norm (A * Y - Y * A) ≤ ((k : ℝ) + 1) * C * Lam_curv ^ 2 * op_norm Y)
    (k : ℕ) :
    op_norm (adIter A X k) ≤
      C ^ k * (Nat.factorial k : ℝ) * Lam_curv ^ (2 * k) * op_norm X := by
  induction k with
  | zero =>
    simp [adIter]
  | succ k ih =>
    change op_norm (A * adIter A X k - adIter A X k * A) ≤
      C ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) * Lam_curv ^ (2 * (k + 1)) * op_norm X
    have h1 : op_norm (A * adIter A X k - adIter A X k * A) ≤
        ((k : ℝ) + 1) * C * Lam_curv ^ 2 * op_norm (adIter A X k) :=
      h_step k (adIter A X k)
    have hcoeff : 0 ≤ ((k : ℝ) + 1) * C * Lam_curv ^ 2 := by positivity
    have h2 : ((k : ℝ) + 1) * C * Lam_curv ^ 2 * op_norm (adIter A X k) ≤
        ((k : ℝ) + 1) * C * Lam_curv ^ 2 *
          (C ^ k * (Nat.factorial k : ℝ) * Lam_curv ^ (2 * k) * op_norm X) :=
      mul_le_mul_of_nonneg_left ih hcoeff
    have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hpowL : Lam_curv ^ (2 * (k + 1)) = Lam_curv ^ 2 * Lam_curv ^ (2 * k) := by ring
    have hpowC : C ^ (k + 1) = C * C ^ k := by ring
    calc op_norm (A * adIter A X k - adIter A X k * A)
        ≤ ((k : ℝ) + 1) * C * Lam_curv ^ 2 * op_norm (adIter A X k) := h1
      _ ≤ ((k : ℝ) + 1) * C * Lam_curv ^ 2 *
            (C ^ k * (Nat.factorial k : ℝ) * Lam_curv ^ (2 * k) * op_norm X) := h2
      _ = (C * C ^ k) * (((k : ℝ) + 1) * (Nat.factorial k : ℝ)) *
            (Lam_curv ^ 2 * Lam_curv ^ (2 * k)) * op_norm X := by ring
      _ = C ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) * Lam_curv ^ (2 * (k + 1)) * op_norm X := by
            rw [← hfac, ← hpowL, ← hpowC]

/-- Factorial cancellation in the Duhamel series:
    `(C^k * k! * Lam_curv^(2k)) / ((k+1)! * M_star^(2k)) = (C * Lam_curv^2 / M_star^2)^k / (k+1)`. -/
theorem duhamel_term_factorial_cancellation
    (C Lam_curv M_star : ℝ) (hM : M_star ≠ 0) (k : ℕ) :
    (C ^ k * (Nat.factorial k : ℝ) * Lam_curv ^ (2 * k)) /
        ((Nat.factorial (k + 1) : ℝ) * M_star ^ (2 * k)) =
      (C * Lam_curv ^ 2 / M_star ^ 2) ^ k / ((k : ℝ) + 1) := by
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hM2k_ne : M_star ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) hM
  have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [hfac]
  have hpow : (C * Lam_curv ^ 2 / M_star ^ 2) ^ k =
      C ^ k * Lam_curv ^ (2 * k) / M_star ^ (2 * k) := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
  rw [hpow]
  field_simp [hfac_ne, hk1_ne, hM2k_ne]

#print axioms curved_space_gevrey1_operator_norm_bound
#print axioms duhamel_term_factorial_cancellation

end UHFT.DeepContinuumFrontiers
