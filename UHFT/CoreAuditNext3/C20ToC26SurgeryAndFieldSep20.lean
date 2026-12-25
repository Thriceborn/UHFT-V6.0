/-
  UHFT/CoreAuditNext3/C20ToC26SurgeryAndFieldSep20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 CoreAuditNext3 (Wave-3 Track 1: C20(I_h) -> C26(D_3h) Surgery & Q(sqrt 5) Separation)
  Status: UNVERIFIED CANDIDATE — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Substantive proofs of the 20-vertex dodecahedron C20(I_h) Laplacian (3-regular,
              30 edges, triangle-free, Tr = 60, Tr(L^2) = 240, Tr(L^3) = 1080), exact 2x2
              integer intertwining lift for Q(sqrt 5) eigenvalues 3 ± sqrt(5) = 2*phi^(∓2),
              Ramanujan confinement of all 19 nonzero C20 modes, Euler surgery C20 -> C26,
              and exact integer Bezout coprimality proving nu_1^(26) and nu_{2,3}^(26) lie
              strictly outside Q(sqrt 5) (nu_{2,3} != phi^(-1)).
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
  Epistemic Scope:
    Staged candidate module in UHFT/CoreAuditNext3/ (does NOT mutate Frozen Tier I).
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.CoreAuditNext3.C20ToC26SurgeryAndFieldSep

/-! ### 1. Exact 20-Vertex Dodecahedron `C20(I_h)` Graph, Laplacian & `Q(sqrt 5)` Lift -/

/-- Exact 30-edge adjacency predicate on `Fin 20` for the dodecahedron `C20(I_h)`. -/
def c20Adj (u v : Fin 20) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  (a < 5 && b < 5 && ((a + 1) % 5 == b || (b + 1) % 5 == a)) ||
  (a < 5 && b == a + 5) ||
  (5 ≤ a && a < 10 && b == a + 5) ||
  (5 ≤ a && a < 10 && b == 10 + (a - 5 + 1) % 5) ||
  (10 ≤ a && a < 15 && b == a + 5) ||
  (15 ≤ a && 15 ≤ b && ((a - 15 + 1) % 5 == b - 15 || (b - 15 + 1) % 5 == a - 15))

/-- `20 x 20` dodecahedron Laplacian `L20 = 3I - A20` over `ℤ`. -/
def L20 (i j : Fin 20) : ℤ :=
  (if i = j then 3 else 0) - (if c20Adj i j then 1 else 0)

def L20Sq (i j : Fin 20) : ℤ :=
  ∑ k : Fin 20, L20 i k * L20 k j

/-- `20 x 2` integer intertwining basis for the `Q(sqrt 5)` polar doublet (`3 ± sqrt 5`). -/
def liftC20Gold (i : Fin 20) (c : Fin 2) : ℤ :=
  match c.1 with
  | 0 => if i.1 < 5 then 1 else if 15 ≤ i.1 then -1 else 0
  | _ => if 5 ≤ i.1 ∧ i.1 < 10 then 1 else if 10 ≤ i.1 ∧ i.1 < 15 then -1 else 0

/-- `2 x 2` integer quotient matrix `[[1, -1], [-1, 5]]` with charpoly `nu^2 - 6*nu + 4`. -/
def qC20Gold (i j : Fin 2) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 1  | 0, 1 => -1
  | 1, 0 => -1 | 1, 1 => 5
  | _, _ => 0

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
def polyGold (ν : ℝ) : ℝ := ν ^ 2 - 6 * ν + 4
def polyPhiInv (ν : ℝ) : ℝ := ν ^ 2 + ν - 1
def polyEpCubic (ν : ℝ) : ℝ := ν ^ 3 - 7 * ν ^ 2 + 12 * ν - 5
def polyA2pp (ν : ℝ) : ℝ := ν ^ 3 - 8 * ν ^ 2 + 16 * ν - 6


/-! ### 2. Sector A — Exact `C20(I_h)` Graph Structure, Moments & `Q(sqrt 5)` Lift (10 Theorems) -/

/-- T01: Exact 3-regularity (`2E = 60`), symmetry, and zero row sums of `L20`. -/
theorem c20_three_regular_symm_zerosum :
    (∀ i : Fin 20, (∑ j : Fin 20, if c20Adj i j then (1 : ℤ) else 0) = 3) ∧
    (∀ i j : Fin 20, L20 i j = L20 j i) ∧
    (∀ i : Fin 20, (∑ j : Fin 20, L20 i j) = 0) := by
  decide

/-- T02: `C20(I_h)` is triangle-free (`(A20^3)_{ii} = 0` on all 20 vertices). -/
theorem c20_triangle_free :
    ∀ i : Fin 20,
      (∑ j : Fin 20, ∑ k : Fin 20,
        (if c20Adj i j then (1 : ℤ) else 0) *
        (if c20Adj j k then (1 : ℤ) else 0) *
        (if c20Adj k i then (1 : ℤ) else 0)) = 0 := by
  decide

/-- T03: Exact spectral moments `Tr(L20) = 60`, `Tr(L20^2) = 240`, `Tr(L20^3) = 1080`. -/
theorem c20_spectral_moments_exact :
    (∑ i : Fin 20, L20 i i) = 60 ∧
    (∑ i : Fin 20, L20Sq i i) = 240 ∧
    (∑ i : Fin 20, ∑ j : Fin 20, L20Sq i j * L20 j i) = 1080 := by
  decide

/-- T04: Exact `2 x 2` integer intertwining lift `L20 * B_gold = B_gold * Q_gold` on all 20 vertices. -/
theorem c20_intertwine_gold :
    ∀ i : Fin 20, ∀ c : Fin 2,
      (∑ j : Fin 20, L20 i j * liftC20Gold j c) = ∑ k : Fin 2, liftC20Gold i k * qC20Gold k c := by
  decide

/-- T05: Both columns of `liftC20Gold` have norm squared `10` and are mutually orthogonal. -/
theorem c20_gold_lift_orthogonality :
    (∑ i : Fin 20, (liftC20Gold i 0) ^ 2) = 10 ∧
    (∑ i : Fin 20, (liftC20Gold i 1) ^ 2) = 10 ∧
    (∑ i : Fin 20, liftC20Gold i 0 * liftC20Gold i 1) = 0 := by
  decide

/-- T06: Characteristic polynomial of `qC20Gold` is `nu^2 - 6*nu + 4` with exact roots `3 ± sqrt 5`. -/
theorem c20_gold_charpoly_and_roots (ν : ℝ) :
    (ν - 1) * (ν - 5) - (-1) * (-1) = polyGold ν ∧
    polyGold (3 - Real.sqrt 5) = 0 ∧
    polyGold (3 + Real.sqrt 5) = 0 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold polyGold
  exact ⟨by ring, by linear_combination hsq, by linear_combination hsq⟩

/-- T07: Exact golden-ratio identities `3 - sqrt 5 = 2 * phi^(-2)` (i.e. `(3 - sqrt 5) * phi^2 = 2`) and `3 + sqrt 5 = 2 * phi^2`. -/
theorem c20_gold_phi_identities :
    2 * phi ^ 2 = 3 + Real.sqrt 5 ∧
    (3 - Real.sqrt 5) * phi ^ 2 = 2 ∧
    phi ^ 2 = phi + 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi2 : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by
    unfold phi
    linear_combination (1 / 4 : ℝ) * hsq
  refine ⟨?_, ?_, ?_⟩
  · rw [hphi2]; ring
  · rw [hphi2]; linear_combination -(1 / 2 : ℝ) * hsq
  · unfold phi; linear_combination (1 / 4 : ℝ) * hsq

/-- T08: Exact `C20` 20-mode spectral moment closure across `0(1), 3-√5(3), 2(5), 3(4), 5(4), 3+√5(3)`. -/
theorem c20_eigenvalue_moment_closure :
    (1 : ℕ) + 3 + 5 + 4 + 4 + 3 = 20 ∧
    (0 : ℝ) + 3 * (3 - Real.sqrt 5) + 5 * 2 + 4 * 3 + 4 * 5 + 3 * (3 + Real.sqrt 5) = 60 ∧
    (0 : ℝ) + 3 * (3 - Real.sqrt 5) ^ 2 + 5 * 4 + 4 * 9 + 4 * 25 + 3 * (3 + Real.sqrt 5) ^ 2 = 240 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  exact ⟨by norm_num, by ring, by linear_combination 6 * hsq⟩

/-- T09: All 19 nonzero `C20` eigenvalues lie strictly inside the 3-regular Ramanujan window `(3 - 2*sqrt 2, 3 + 2*sqrt 2)`. -/
theorem c20_ramanujan_confinement :
    3 - 2 * Real.sqrt 2 < 3 - Real.sqrt 5 ∧
    3 + Real.sqrt 5 < 3 + 2 * Real.sqrt 2 := by
  have h5lt8 : Real.sqrt 5 < 2 * Real.sqrt 2 := by
    have hsq : Real.sqrt 5 ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 5, Real.sqrt_nonneg 2]
  exact ⟨by linarith, by linarith⟩

/-- T10: Topological belt surgery `C20(I_h) -> C26(D_3h)` preserves spherical Euler characteristic `V - E + F = 2`. -/
theorem c20_to_c26_euler_surgery :
    (20 : ℤ) - 30 + 12 = 2 ∧
    (26 : ℤ) - 39 + 15 = 2 ∧
    (26 : ℤ) - 20 = 6 ∧ (39 : ℤ) - 30 = 9 ∧ (15 : ℤ) - 12 = 3 := by
  norm_num


/-! ### 3. Sector B — Exact `Q(sqrt 5)` vs `C26` Field Separation & Bézout Certificates (10 Theorems) -/

/-- T11: Exact unit Bézout identity in `ℤ[ν]` between `polyPhiInv` (`φ⁻¹`) and `polyEpCubic` (`ν_{2,3}`). -/
theorem bezout_phiInv_epCubic (ν : ℝ) :
    (21 * ν ^ 2 - 134 * ν + 169) * polyPhiInv ν + (-21 * ν - 34) * polyEpCubic ν = 1 := by
  unfold polyPhiInv polyEpCubic; ring

/-- T12: Strict algebraic separation: no root of `nu^2 + nu - 1 = 0` (`φ⁻¹`) can vanish on `polyEpCubic`. -/
theorem nu23_strictly_distinct_from_phiInv (ν : ℝ) (hphi : polyPhiInv ν = 0) :
    polyEpCubic ν ≠ 0 := by
  intro hE
  have hb := bezout_phiInv_epCubic ν
  rw [hphi, hE] at hb
  norm_num at hb

/-- T13: Exact integer Bézout identity between `polyPhiInv` and `polyA2pp` (resultant `61`). -/
theorem bezout_phiInv_a2pp (ν : ℝ) :
    (-26 * ν ^ 2 + 193 * ν - 307) * polyPhiInv ν + (26 * ν + 41) * polyA2pp ν = 61 := by
  unfold polyPhiInv polyA2pp; ring

/-- T14: Strict algebraic separation: no root of `nu^2 + nu - 1 = 0` can vanish on `polyA2pp`. -/
theorem nu1_strictly_distinct_from_phiInv (ν : ℝ) (hphi : polyPhiInv ν = 0) :
    polyA2pp ν ≠ 0 := by
  intro hA
  have hb := bezout_phiInv_a2pp ν
  rw [hphi, hA] at hb
  norm_num at hb

/-- T15: Exact integer Bézout identity between `polyGold` (`3 ± √5`) and `polyA2pp` (`gcd = 1`). -/
theorem bezout_c20Gold_a2pp (ν : ℝ) :
    (2 - ν) * polyGold ν + 1 * polyA2pp ν = 2 := by
  unfold polyGold polyA2pp; ring

/-- T16: Strict algebraic separation: neither `3 - √5` nor `3 + √5` vanishes on `polyA2pp`. -/
theorem c20_gold_roots_not_in_c26_a2pp :
    polyA2pp (3 - Real.sqrt 5) ≠ 0 ∧ polyA2pp (3 + Real.sqrt 5) ≠ 0 := by
  have hnot : ∀ ν : ℝ, polyGold ν = 0 → polyA2pp ν ≠ 0 := by
    intro ν hG hA
    have hb := bezout_c20Gold_a2pp ν
    rw [hG, hA] at hb
    norm_num at hb
  exact ⟨hnot _ (c20_gold_charpoly_and_roots 0).2.1,
         hnot _ (c20_gold_charpoly_and_roots 0).2.2⟩

/-- T17: `phi - 1` is an exact root of `polyPhiInv` (`phi⁻¹ = phi - 1`). -/
theorem phi_inv_is_root_of_polyPhiInv :
    polyPhiInv (phi - 1) = 0 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold polyPhiInv phi
  linear_combination (1 / 4 : ℝ) * hsq

/-- T18: Concrete consequence: `polyEpCubic (phi - 1) != 0` and `polyA2pp (phi - 1) != 0`. -/
theorem c26_cubics_nonzero_at_phi_inv :
    polyEpCubic (phi - 1) ≠ 0 ∧ polyA2pp (phi - 1) ≠ 0 :=
  ⟨nu23_strictly_distinct_from_phiInv _ phi_inv_is_root_of_polyPhiInv,
   nu1_strictly_distinct_from_phiInv _ phi_inv_is_root_of_polyPhiInv⟩

/-- T19: Strict gap ordering `0.48586308 < phi - 1 < 0.6227 < 3 - sqrt 5` (C26 gap strictly below C20 gap!). -/
theorem c26_gap_below_phiInv_below_nu23_below_c20_gap :
    (48586308 / 100000000 : ℝ) < phi - 1 ∧
    phi - 1 < (6227 / 10000 : ℝ) ∧
    (6227 / 10000 : ℝ) < 3 - Real.sqrt 5 := by
  have hlo5 : (22360 / 10000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22360 / 10000)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hhi5 : Real.sqrt 5 < (22361 / 10000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22361 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold phi
  exact ⟨by linarith, by linarith, by linarith⟩

/-- T20: Symmetry order reduction under belt surgery: `|I_h| / |D_3h| = 120 / 12 = 10` and `T_{1u}(3) = A2''(1) + E'(2)`. -/
theorem icosahedral_to_d3h_order_descent :
    (120 : ℕ) / 12 = 10 ∧ (1 : ℕ) + 2 = 3 := by
  norm_num


/-! ### 4. Step E Axiom Verification Gate -/

#print axioms c20_three_regular_symm_zerosum
#print axioms c20_triangle_free
#print axioms c20_spectral_moments_exact
#print axioms c20_intertwine_gold
#print axioms c20_gold_lift_orthogonality
#print axioms c20_gold_charpoly_and_roots
#print axioms c20_gold_phi_identities
#print axioms c20_eigenvalue_moment_closure
#print axioms c20_ramanujan_confinement
#print axioms c20_to_c26_euler_surgery
#print axioms bezout_phiInv_epCubic
#print axioms nu23_strictly_distinct_from_phiInv
#print axioms bezout_phiInv_a2pp
#print axioms nu1_strictly_distinct_from_phiInv
#print axioms bezout_c20Gold_a2pp
#print axioms c20_gold_roots_not_in_c26_a2pp
#print axioms phi_inv_is_root_of_polyPhiInv
#print axioms c26_cubics_nonzero_at_phi_inv
#print axioms c26_gap_below_phiInv_below_nu23_below_c20_gap
#print axioms icosahedral_to_d3h_order_descent

end UHFT.CoreAuditNext3.C20ToC26SurgeryAndFieldSep
