import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# UHFT Core / Track 3: Exact D_{3h} Quotient Cubic & C_{26} Topological Invariants
Grounds UHFT Open-Ends §1.1 and UHFT V2.0 §2–§4:
1. Tight numerical bracketing of the fundamental `A_2''` spectral gap `nu_1` as the root of
   `P(nu) = nu^3 - 8*nu^2 + 16*nu - 6 = 0` inside `(0.48586, 0.48587)`.
2. Exact Vieta relations for the three `A_2''` eigenvalues (`r1 + r2 + r3 = 8`,
   `r1*r2 + r2*r3 + r3*r1 = 16`, `r1*r2*r3 = 6`).
3. `C_{26}(D_{3h})` combinatorial invariants: 3-regularity (`3*26 = 2*39`), first Betti number
   `beta_1 = 39 - 26 + 1 = 14`, and `gcd(3, 26) = 1`.
4. Exact UV passband ceiling `nu_max = 4 + sqrt 2` lying inside the Ramanujan interval
   `[3 - 2*sqrt 2, 3 + 2*sqrt 2]`.
-/

namespace UHFT.D3hQuotientExactCubic

/-- Characteristic polynomial `P(nu) = nu^3 - 8*nu^2 + 16*nu - 6` of the `A_2''` quotient
    matrix of `C_{26}(D_{3h})`. -/
def a2ppCubic (nu : ℝ) : ℝ :=
  nu ^ 3 - 8 * nu ^ 2 + 16 * nu - 6

/-- Exact sign-change bracketing of the fundamental spectral gap `nu_1`:
    `P(0.48586) < 0` and `P(0.48587) > 0`, trapping `nu_1 ∈ (0.48586, 0.48587)`. -/
theorem a2pp_cubic_root_bracketing :
    a2ppCubic 0.48586 < 0 ∧ 0 < a2ppCubic 0.48587 := by
  unfold a2ppCubic
  refine ⟨by norm_num, by norm_num⟩

/-- Exact Vieta expansion for any three roots `r1, r2, r3` of the `A_2''` cubic:
    if `P(nu) = (nu - r1)*(nu - r2)*(nu - r3)` identically, then `r1 + r2 + r3 = 8`,
    `r1*r2 + r2*r3 + r3*r1 = 16`, and `r1*r2*r3 = 6` (by matching coefficients at `nu = 0, 1, -1`). -/
theorem a2pp_cubic_vieta_relations
    (r1 r2 r3 : ℝ)
    (h_factor : ∀ nu : ℝ, a2ppCubic nu = (nu - r1) * (nu - r2) * (nu - r3)) :
    r1 + r2 + r3 = 8 ∧
      r1 * r2 + r2 * r3 + r3 * r1 = 16 ∧
      r1 * r2 * r3 = 6 := by
  have h0 := h_factor 0
  have h1 := h_factor 1
  have hm1 := h_factor (-1)
  unfold a2ppCubic at h0 h1 hm1
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Combinatorial invariants of the `C_{26}(D_{3h})` fullerene graph:
    `V = 26`, `E = 39`, `3*V = 2*E` (3-regular), first Betti number `E - V + 1 = 14`,
    and `Nat.gcd 3 26 = 1` (blocking 3-fold degenerate ring resonance). -/
theorem c26_combinatorial_and_betti_invariants :
    3 * 26 = 2 * 39 ∧ 39 - 26 + 1 = 14 ∧ Nat.gcd 3 26 = 1 := by
  refine ⟨by norm_num, by norm_num, by decide⟩

/-- The `C_{26}(D_{3h})` UV passband ceiling `nu_max = 4 + sqrt 2` satisfies
    `5.414 < nu_max < 5.415` and lies strictly inside the 3-regular Ramanujan upper bound
    `3 + 2 * sqrt 2`. -/
theorem uv_passband_ceiling_inside_ramanujan :
    5.414 < 4 + Real.sqrt 2 ∧
      4 + Real.sqrt 2 < 5.415 ∧
      4 + Real.sqrt 2 < 3 + 2 * Real.sqrt 2 := by
  have h1414 : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h1415 : Real.sqrt 2 < (1.415 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨by linarith, by linarith, by linarith⟩

#print axioms a2pp_cubic_root_bracketing
#print axioms a2pp_cubic_vieta_relations
#print axioms c26_combinatorial_and_betti_invariants
#print axioms uv_passband_ceiling_inside_ramanujan

end UHFT.D3hQuotientExactCubic
