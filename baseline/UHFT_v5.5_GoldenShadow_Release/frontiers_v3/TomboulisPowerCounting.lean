import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# UHFT Track 1: Tomboulis Form-Factor 2-Loop+ Power Counting (Koshelev–Melichev–Rachwal 2025/2026)
Formalizes the superficial degree of UV divergence `omega(n, L) = 4 - 2*(n - 1)*(L - 1)`
in D = 4 dimensions for nonlocal quantum gravity with entire form factors `exp(gamma(Box/M_*^2))`
having UV monomial degree `n >= 1` (`gamma(z) ~ z^n`) at loop order `L >= 1`.
-/

namespace UHFT.TomboulisPowerCounting

/-- Superficial degree of UV divergence in D = 4 for a Tomboulis form factor of degree `n`
    at loop order `L`. -/
def superficialDegree (n L : ℤ) : ℤ :=
  4 - 2 * (n - 1) * (L - 1)

/-- At 1-loop (`L = 1`), the superficial degree of divergence is `4` for any degree `n`,
    where Koshelev–Melichev–Rachwal (2025/2026) `b_C = b_R = 0` cancels log divergences. -/
theorem tomboulis_one_loop_degree (n : ℤ) :
    superficialDegree n 1 = 4 := by
  unfold superficialDegree
  ring

/-- For minimal exponential form factor `n = 1` (`exp(Box / M_*^2)`), `omega(1, L) = 4`
    at all loop orders `L`, so `L >= 2` remains power-counting marginal. -/
theorem tomboulis_n1_marginal_all_loops (L : ℤ) :
    superficialDegree 1 L = 4 := by
  unfold superficialDegree
  ring

/-- For quadratic or higher Tomboulis form factors (`n >= 2`), every multi-loop diagram
    (`L >= 2`) has strictly reduced divergence `omega(n, L) <= 2 < 4`. -/
theorem tomboulis_n_ge_2_two_loop_improved (n L : ℤ) (hn : 2 ≤ n) (hL : 2 ≤ L) :
    superficialDegree n L ≤ 2 := by
  unfold superficialDegree
  nlinarith

/-- For quadratic Tomboulis form factors (`n = 2`), all diagrams at `L >= 3` loops
    have `omega(2, L) <= 0` (superficially UV finite). -/
theorem tomboulis_n2_three_loop_finite (L : ℤ) (hL : 3 ≤ L) :
    superficialDegree 2 L ≤ 0 := by
  unfold superficialDegree
  linarith

/-- For cubic or higher Tomboulis form factors (`n >= 3`), ALL higher-loop diagrams
    (`L >= 2`) satisfy `omega(n, L) <= 0`, confining UV divergences strictly to 1-loop. -/
theorem tomboulis_n_ge_3_all_higher_loops_finite (n L : ℤ) (hn : 3 ≤ n) (hL : 2 ≤ L) :
    superficialDegree n L ≤ 0 := by
  unfold superficialDegree
  nlinarith

#print axioms tomboulis_one_loop_degree
#print axioms tomboulis_n1_marginal_all_loops
#print axioms tomboulis_n_ge_2_two_loop_improved
#print axioms tomboulis_n2_three_loop_finite
#print axioms tomboulis_n_ge_3_all_higher_loops_finite

end UHFT.TomboulisPowerCounting
