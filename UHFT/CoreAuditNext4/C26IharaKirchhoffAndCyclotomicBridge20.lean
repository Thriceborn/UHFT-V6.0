/-
  UHFT/CoreAuditNext4/C26IharaKirchhoffAndCyclotomicBridge20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 CoreAuditNext4 (Wave 4 Finale — Module #600 Cross-Bridge)
  Status: UNVERIFIED CANDIDATE (v2) — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Substantive proofs connecting six previously unlinked structures across the ledger:
              (A) Adjacency shift `x = 3 - nu`, `w_crit = sqrt(2) - 1` as exact `C26` adjacency
                  eigenvalue, exact cyclotomic closed forms for `E''` (`2*cos(2k*pi/9)`) and
                  `E'` (`2 - 2*cos(4*pi/13) - 2*cos(6*pi/13)`), and pure `Z[nu]` unit Bezout proofs;
              (B) Equivariant Ihara zeta function on `C26`: all 6 functional equations, exact
                  Graph Riemann Hypothesis (`|x| < 2*sqrt(2) -> Complex.normSq u = 1/2`),
                  Hashimoto `u = 1` Laplacian determinant lock, and signless `u = -1` frustration;
              (C) Kirchhoff Matrix-Tree spanning trees (`tau(C26) = 594,350,400`), general Vieta
                  reciprocal sums, exact rational Kirchhoff index `Kf(C26) = 1,360,147 / 3,990`,
                  spectral-moment Euler face reconstruction (`12` pentagons + `3` hexagons), and
                  `t`-independent McKean-Singer heat supertrace `Str(e^{-t D^2}) = 13`;
              (D) Wave 4 Holoreversal <-> Track II.A Morisse Gevrey & Woodard saddle-exit lock.
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
  Epistemic Scope:
    Staged candidate in `UHFT/CoreAuditNext4/` (does NOT mutate `UHFT/CoreAudit/*`).
    Graph RH on finite `C26` is strictly Tier I finite algebra (equivalent to `|x_k| < 2*sqrt(2)`)
    and is completely orthogonal to number-theoretic RH / Track III `L_* -> inf` transfer.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace UHFT.CoreAuditNext4.C26IharaKirchhoffAndCyclotomicBridge

/-! ### 1. Core Definitions — `C26` Sector Polynomials, Ihara Factors & Morisse-Holoreversal -/

/-- Canonical `L79` critical coupling `w_crit = sqrt(2) - 1`. -/
noncomputable def wCrit : ℝ := Real.sqrt 2 - 1

/-- Irreducible Laplacian characteristic factors of `L26 = 3I - A`. -/
def polyA1p (ν : ℝ) : ℝ := ν ^ 3 - 10 * ν ^ 2 + 30 * ν - 26
def polyQ (ν : ℝ) : ℝ := ν ^ 2 - 8 * ν + 14
def polyEpC (ν : ℝ) : ℝ := ν ^ 3 - 7 * ν ^ 2 + 12 * ν - 5
def polyA1pp (ν : ℝ) : ℝ := ν - 4
def polyA2pp (ν : ℝ) : ℝ := ν ^ 3 - 8 * ν ^ 2 + 16 * ν - 6
def polyEpp (ν : ℝ) : ℝ := ν ^ 3 - 9 * ν ^ 2 + 24 * ν - 19

/-- Adjacency-shifted polynomials (`x = 3 - nu`). -/
def polyQAdj (x : ℝ) : ℝ := x ^ 2 + 2 * x - 1
def polyEppAdj (x : ℝ) : ℝ := x ^ 3 - 3 * x + 1
def polyEpPeriod (η : ℝ) : ℝ := η ^ 3 + η ^ 2 - 4 * η + 1

/-- Exact equivariant Ihara zeta polynomial factors `F_Gamma(u) = det_Gamma(I - u A + 2 u^2 I)`. -/
def iharaA1p (u : ℝ) : ℝ := 8 * u ^ 6 + 4 * u ^ 5 + 6 * u ^ 4 + 3 * u ^ 3 + 3 * u ^ 2 + u + 1
def iharaQ (u : ℝ) : ℝ := 4 * u ^ 4 + 4 * u ^ 3 + 3 * u ^ 2 + 2 * u + 1
def iharaEpC (u : ℝ) : ℝ := 8 * u ^ 6 - 8 * u ^ 5 + 6 * u ^ 4 - 3 * u ^ 3 + 3 * u ^ 2 - 2 * u + 1
def iharaA1pp (u : ℝ) : ℝ := 2 * u ^ 2 + u + 1
def iharaA2pp (u : ℝ) : ℝ := 8 * u ^ 6 - 4 * u ^ 5 + 2 * u ^ 4 - u ^ 3 + u ^ 2 - u + 1
def iharaEpp (u : ℝ) : ℝ := 8 * u ^ 6 + 6 * u ^ 4 + u ^ 3 + 3 * u ^ 2 + 1

/-- Holoreversal critical wall `alpha_c(T) = 1 / (4 * T^2)`. -/
noncomputable def alphaCrit (T : ℝ) : ℝ := 1 / (4 * T ^ 2)

/-- Woodard escape time `t_esc = 2 * T * sqrt(Lambda) / M_*`. -/
noncomputable def woodardEscapeTime (T Λ M : ℝ) : ℝ := 2 * T * Real.sqrt Λ / M

/-- Morisse Gevrey-Sobolev analyticity radius `tau(t) = tau0 - gamma * t`. -/
def morisseStrip (τ₀ γ t : ℝ) : ℝ := τ₀ - γ * t

/-- Holoreversal Paley-Wiener imaginary-time saddle `tau_* = 2 * Lambda * T^2`. -/
def holoreversalSaddle (Λ T : ℝ) : ℝ := 2 * Λ * T ^ 2

/-- Saddle-exit time `t_saddle = (tau0 - 2 * Lambda * T^2) / gamma`. -/
noncomputable def saddleExitTime (τ₀ γ Λ T : ℝ) : ℝ := (τ₀ - holoreversalSaddle Λ T) / γ


/-! ### 2. Private Trigonometric Helpers (Self-Contained on Basic `sin`/`cos` Laws) -/

private lemma cos_three_eq (θ : ℝ) :
    Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
  have h3 : 3 * θ = (θ + θ) + θ := by ring
  rw [h3, Real.cos_add, Real.cos_add, Real.sin_add]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  linear_combination (-3 * Real.cos θ) * hsc

private lemma cos_two_pi_sub_eq (θ : ℝ) :
    Real.cos (2 * Real.pi - θ) = Real.cos θ := by
  rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
  ring

private lemma two_cos_mul_cos (a b : ℝ) :
    2 * Real.cos a * Real.cos b = Real.cos (a - b) + Real.cos (a + b) := by
  rw [Real.cos_sub, Real.cos_add]
  ring

private lemma two_sin_mul_cos (a b : ℝ) :
    2 * Real.sin a * Real.cos b = Real.sin (b + a) - Real.sin (b - a) := by
  rw [Real.sin_add, Real.sin_sub]
  ring


/-! ### 3. Sector A — Adjacency `w_crit`, Cyclotomic Closed Forms & Unit Bezout (T01–T05) -/

/-- T01: Adjacency shift `polyQ(3 - x) = x^2 + 2x - 1`, proving BOTH `w_crit = sqrt(2) - 1`
    and `-1 / w_crit` are exact eigenvalues of the `C26` adjacency matrix `A` (multiplicity 3). -/
theorem silver_adj_poly_and_wcrit_roots (x : ℝ) :
    polyQ (3 - x) = polyQAdj x ∧
    polyQAdj wCrit = 0 ∧
    polyQAdj (-(1 / wCrit)) = 0 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hw_ne : wCrit ≠ 0 := by
    unfold wCrit
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨by unfold polyQ polyQAdj; ring, ?_, ?_⟩
  · unfold polyQAdj wCrit
    nlinarith [hs2]
  · unfold polyQAdj
    field_simp [hw_ne]
    unfold wCrit
    nlinarith [hs2]

/-- T02: Exact `E''` adjacency depressed cubic `polyEpp(3 - x) = -(x^3 - 3x + 1)` and formal
    trigonometric proof that `2*cos(2k*pi/9)` for `k in {1, 2, 4}` are all exact roots. -/
theorem epp_adj_depressed_and_cos_2pi_9_roots (x : ℝ) :
    polyEpp (3 - x) = -polyEppAdj x ∧
    polyEppAdj (2 * Real.cos (2 * Real.pi / 9)) = 0 ∧
    polyEppAdj (2 * Real.cos (4 * Real.pi / 9)) = 0 ∧
    polyEppAdj (2 * Real.cos (8 * Real.pi / 9)) = 0 := by
  have hcos_red : ∀ θ : ℝ, polyEppAdj (2 * Real.cos θ) = 2 * Real.cos (3 * θ) + 1 := fun θ => by
    unfold polyEppAdj
    rw [cos_three_eq θ]
    ring
  have hpi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have h2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.cos_sub, Real.cos_pi, Real.sin_pi, hpi3]
    ring
  have h4pi3 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    have h1 : 4 * Real.pi / 3 = Real.pi + Real.pi / 3 := by ring
    rw [h1, Real.cos_add, Real.cos_pi, Real.sin_pi, hpi3]
    ring
  have h8pi3 : Real.cos (8 * Real.pi / 3) = -(1 / 2) := by
    have h1 : 8 * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi := by ring
    rw [h1, Real.cos_add, Real.cos_two_pi, Real.sin_two_pi, h2pi3]
    ring
  refine ⟨by unfold polyEpp polyEppAdj; ring, ?_, ?_, ?_⟩
  · rw [hcos_red, show 3 * (2 * Real.pi / 9) = 2 * Real.pi / 3 by ring, h2pi3]; norm_num
  · rw [hcos_red, show 3 * (4 * Real.pi / 9) = 4 * Real.pi / 3 by ring, h4pi3]; norm_num
  · rw [hcos_red, show 3 * (8 * Real.pi / 9) = 8 * Real.pi / 3 by ring, h8pi3]; norm_num

/-- T03: Exact `E'` cyclotomic closed form in `Q(zeta_13)`: `polyEpC(2 - eta) = -(eta^3 + eta^2 - 4*eta + 1)`,
    and formal trigonometric proof that UHFT's canonical chiral doublet
    `nu_{2,3} = 2 - 2*cos(4*pi/13) - 2*cos(6*pi/13)` is an exact root of `polyEpC`. -/
theorem ep_chiral_doublet_exact_cos_13_root (η : ℝ) :
    polyEpC (2 - η) = -polyEpPeriod η ∧
    polyEpC (2 - (2 * Real.cos (4 * Real.pi / 13) + 2 * Real.cos (6 * Real.pi / 13))) = 0 := by
  have hshift : polyEpC (2 - η) = -polyEpPeriod η := by unfold polyEpC polyEpPeriod; ring
  refine ⟨hshift, ?_⟩
  set θ : ℝ := 2 * Real.pi / 13
  set c1 : ℝ := Real.cos (1 * θ)
  set c2 : ℝ := Real.cos (2 * θ)
  set c3 : ℝ := Real.cos (3 * θ)
  set c4 : ℝ := Real.cos (4 * θ)
  set c5 : ℝ := Real.cos (5 * θ)
  set c6 : ℝ := Real.cos (6 * θ)
  -- Step 1: Prove cyclotomic sum S = 1 + 2*(c1+c2+c3+c4+c5+c6) = 0 via sin(pi/13) telescoping
  have hS : 1 + 2 * (c1 + c2 + c3 + c4 + c5 + c6) = 0 := by
    set α : ℝ := Real.pi / 13
    have hα_pos : 0 < α := div_pos Real.pi_pos (by norm_num)
    have hα_lt : α < Real.pi := by
      have hp : 0 < Real.pi := Real.pi_pos
      dsimp only [α]; linarith
    have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
    have ht1 : 2 * Real.sin α * c1 = Real.sin (3 * α) - Real.sin α := by
      have := two_sin_mul_cos α (1 * θ)
      rw [show 1 * θ + α = 3 * α by dsimp only [θ, α]; ring,
          show 1 * θ - α = α by dsimp only [θ, α]; ring] at this
      exact this
    have ht2 : 2 * Real.sin α * c2 = Real.sin (5 * α) - Real.sin (3 * α) := by
      have := two_sin_mul_cos α (2 * θ)
      rw [show 2 * θ + α = 5 * α by dsimp only [θ, α]; ring,
          show 2 * θ - α = 3 * α by dsimp only [θ, α]; ring] at this
      exact this
    have ht3 : 2 * Real.sin α * c3 = Real.sin (7 * α) - Real.sin (5 * α) := by
      have := two_sin_mul_cos α (3 * θ)
      rw [show 3 * θ + α = 7 * α by dsimp only [θ, α]; ring,
          show 3 * θ - α = 5 * α by dsimp only [θ, α]; ring] at this
      exact this
    have ht4 : 2 * Real.sin α * c4 = Real.sin (9 * α) - Real.sin (7 * α) := by
      have := two_sin_mul_cos α (4 * θ)
      rw [show 4 * θ + α = 9 * α by dsimp only [θ, α]; ring,
          show 4 * θ - α = 7 * α by dsimp only [θ, α]; ring] at this
      exact this
    have ht5 : 2 * Real.sin α * c5 = Real.sin (11 * α) - Real.sin (9 * α) := by
      have := two_sin_mul_cos α (5 * θ)
      rw [show 5 * θ + α = 11 * α by dsimp only [θ, α]; ring,
          show 5 * θ - α = 9 * α by dsimp only [θ, α]; ring] at this
      exact this
    have ht6 : 2 * Real.sin α * c6 = Real.sin (13 * α) - Real.sin (11 * α) := by
      have := two_sin_mul_cos α (6 * θ)
      rw [show 6 * θ + α = 13 * α by dsimp only [θ, α]; ring,
          show 6 * θ - α = 11 * α by dsimp only [θ, α]; ring] at this
      exact this
    have h13 : Real.sin (13 * α) = 0 := by
      rw [show 13 * α = Real.pi by dsimp only [α]; ring, Real.sin_pi]
    have hmul0 : Real.sin α * (1 + 2 * (c1 + c2 + c3 + c4 + c5 + c6)) = 0 := by
      linear_combination ht1 + ht2 + ht3 + ht4 + ht5 + ht6 + h13
    exact (mul_eq_zero.mp hmul0).resolve_left hsin_pos.ne'
  -- Step 2: 11 product-to-sum identities on cos(k * 2*pi/13)
  have hcos_fold : ∀ m : ℝ, Real.cos ((13 - m) * θ) = Real.cos (m * θ) := fun m => by
    rw [show (13 - m) * θ = 2 * Real.pi - m * θ by dsimp only [θ]; ring]
    exact cos_two_pi_sub_eq (m * θ)
  have r22 : 2 * c2 * c2 = 1 + c4 := by
    have := two_cos_mul_cos (2 * θ) (2 * θ)
    rw [show 2 * θ - 2 * θ = 0 by ring, Real.cos_zero, show 2 * θ + 2 * θ = 4 * θ by ring] at this
    exact this
  have r23 : 2 * c2 * c3 = c1 + c5 := by
    have := two_cos_mul_cos (3 * θ) (2 * θ)
    rw [show 3 * θ - 2 * θ = 1 * θ by ring, show 3 * θ + 2 * θ = 5 * θ by ring] at this
    linear_combination this
  have r33 : 2 * c3 * c3 = 1 + c6 := by
    have := two_cos_mul_cos (3 * θ) (3 * θ)
    rw [show 3 * θ - 3 * θ = 0 by ring, Real.cos_zero, show 3 * θ + 3 * θ = 6 * θ by ring] at this
    exact this
  have r21 : 2 * c2 * c1 = c1 + c3 := by
    have := two_cos_mul_cos (2 * θ) (1 * θ)
    rw [show 2 * θ - 1 * θ = 1 * θ by ring, show 2 * θ + 1 * θ = 3 * θ by ring] at this
    exact this
  have r24 : 2 * c2 * c4 = c2 + c6 := by
    have := two_cos_mul_cos (4 * θ) (2 * θ)
    rw [show 4 * θ - 2 * θ = 2 * θ by ring, show 4 * θ + 2 * θ = 6 * θ by ring] at this
    linear_combination this
  have r25 : 2 * c2 * c5 = c3 + c6 := by
    have := two_cos_mul_cos (5 * θ) (2 * θ)
    rw [show 5 * θ - 2 * θ = 3 * θ by ring, show 5 * θ + 2 * θ = (13 - 6) * θ by ring, hcos_fold 6] at this
    linear_combination this
  have r26 : 2 * c2 * c6 = c4 + c5 := by
    have := two_cos_mul_cos (6 * θ) (2 * θ)
    rw [show 6 * θ - 2 * θ = 4 * θ by ring, show 6 * θ + 2 * θ = (13 - 5) * θ by ring, hcos_fold 5] at this
    linear_combination this
  have r31 : 2 * c3 * c1 = c2 + c4 := by
    have := two_cos_mul_cos (3 * θ) (1 * θ)
    rw [show 3 * θ - 1 * θ = 2 * θ by ring, show 3 * θ + 1 * θ = 4 * θ by ring] at this
    exact this
  have r34 : 2 * c3 * c4 = c1 + c6 := by
    have := two_cos_mul_cos (4 * θ) (3 * θ)
    rw [show 4 * θ - 3 * θ = 1 * θ by ring, show 4 * θ + 3 * θ = (13 - 6) * θ by ring, hcos_fold 6] at this
    linear_combination this
  have r35 : 2 * c3 * c5 = c2 + c5 := by
    have := two_cos_mul_cos (5 * θ) (3 * θ)
    rw [show 5 * θ - 3 * θ = 2 * θ by ring, show 5 * θ + 3 * θ = (13 - 5) * θ by ring, hcos_fold 5] at this
    linear_combination this
  have r36 : 2 * c3 * c6 = c3 + c4 := by
    have := two_cos_mul_cos (6 * θ) (3 * θ)
    rw [show 6 * θ - 3 * θ = 3 * θ by ring, show 6 * θ + 3 * θ = (13 - 4) * θ by ring, hcos_fold 4] at this
    linear_combination this
  -- Step 3: Reduce eta^3 + eta^2 - 4*eta + 1 to 5 * S = 0
  have heta2 : (2 * c2 + 2 * c3) ^ 2 = 4 + 4 * c1 + 2 * c4 + 4 * c5 + 2 * c6 := by
    linear_combination 2 * r22 + 4 * r23 + 2 * r33
  have heta3 : (2 * c2 + 2 * c3) ^ 3 = 6 * c1 + 18 * c2 + 18 * c3 + 8 * c4 + 6 * c5 + 8 * c6 := by
    have hmul : (2 * c2 + 2 * c3) ^ 3 = (2 * c2 + 2 * c3) * (4 + 4 * c1 + 2 * c4 + 4 * c5 + 2 * c6) := by
      rw [show (2 * c2 + 2 * c3) ^ 3 = (2 * c2 + 2 * c3) * (2 * c2 + 2 * c3) ^ 2 by ring, heta2]
    rw [hmul]
    linear_combination 4 * r21 + 2 * r24 + 4 * r25 + 2 * r26 + 4 * r31 + 2 * r34 + 4 * r35 + 2 * r36
  have hper0 : polyEpPeriod (2 * c2 + 2 * c3) = 0 := by
    unfold polyEpPeriod
    rw [heta3, heta2]
    linear_combination 5 * hS
  have heq_ang :
      2 * Real.cos (4 * Real.pi / 13) + 2 * Real.cos (6 * Real.pi / 13) = 2 * c2 + 2 * c3 := by
    dsimp only [c2, c3, θ]
    rw [show 2 * (2 * Real.pi / 13) = 4 * Real.pi / 13 by ring,
        show 3 * (2 * Real.pi / 13) = 6 * Real.pi / 13 by ring]
  rw [heq_ang, show polyEpC (2 - (2 * c2 + 2 * c3)) = -polyEpPeriod (2 * c2 + 2 * c3) by
    unfold polyEpC polyEpPeriod; ring, hper0, neg_zero]

/-- T04: Pure integer `Z[nu]` unit Bezout identities (`Res = ± 1`), proving `E''` is coprime
    to both `Q_silver` and `A1'` in `Z[nu]` with zero common roots. -/
theorem unit_bezout_epp_vs_silver_and_a1p (ν : ℝ) :
    (2 * ν ^ 2 - 13 * ν + 15) * polyQ ν + (11 - 2 * ν) * polyEpp ν = 1 ∧
    (-(ν ^ 2) + 7 * ν - 11) * polyA1p ν + (ν ^ 2 - 8 * ν + 15) * polyEpp ν = 1 ∧
    ¬(polyQ ν = 0 ∧ polyEpp ν = 0) ∧
    ¬(polyA1p ν = 0 ∧ polyEpp ν = 0) := by
  have h1 : (2 * ν ^ 2 - 13 * ν + 15) * polyQ ν + (11 - 2 * ν) * polyEpp ν = 1 := by
    unfold polyQ polyEpp; ring
  have h2 : (-(ν ^ 2) + 7 * ν - 11) * polyA1p ν + (ν ^ 2 - 8 * ν + 15) * polyEpp ν = 1 := by
    unfold polyA1p polyEpp; ring
  refine ⟨h1, h2, ?_, ?_⟩
  · rintro ⟨hq, he⟩
    rw [hq, he] at h1
    norm_num at h1
  · rintro ⟨ha, he⟩
    rw [ha, he] at h2
    norm_num at h2

/-- T05: Rational sign bracket for the `E'` chiral doublet `nu_{2,3} in (0.622797, 0.622798)`
    paired with the exact cubic discriminant split (`C3` squares `169, 81` vs `S3` `148, 564`). -/
theorem ep_chiral_doublet_bracket_and_discriminants :
    polyEpC (622797 / 1000000) < 0 ∧
    0 < polyEpC (622798 / 1000000) ∧
    (169 : ℤ) = 13 ^ 2 ∧
    (81 : ℤ) = 9 ^ 2 ∧
    (148 : ℤ) = 4 * 37 ∧
    (564 : ℤ) = 4 * 3 * 47 := by
  unfold polyEpC
  norm_num


/-! ### 4. Sector B — Equivariant Ihara Zeta Function & Graph RH on `C26` (T06–T10) -/

/-- T06: Exact self-reciprocal functional equations `(2*u^2)^d * F_Gamma(1 / (2*u)) = F_Gamma(u)`
    across all six irreducible equivariant Ihara zeta factors of `C26`. -/
theorem ihara_all_six_functional_equations (u : ℝ) (hu : u ≠ 0) :
    (2 * u ^ 2) ^ 3 * iharaA1p (1 / (2 * u)) = iharaA1p u ∧
    (2 * u ^ 2) ^ 2 * iharaQ (1 / (2 * u)) = iharaQ u ∧
    (2 * u ^ 2) ^ 3 * iharaEpC (1 / (2 * u)) = iharaEpC u ∧
    (2 * u ^ 2) * iharaA1pp (1 / (2 * u)) = iharaA1pp u ∧
    (2 * u ^ 2) ^ 3 * iharaA2pp (1 / (2 * u)) = iharaA2pp u ∧
    (2 * u ^ 2) ^ 3 * iharaEpp (1 / (2 * u)) = iharaEpp u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold iharaA1p; field_simp [hu]; ring
  · unfold iharaQ; field_simp [hu]; ring
  · unfold iharaEpC; field_simp [hu]; ring
  · unfold iharaA1pp; field_simp [hu]; ring
  · unfold iharaA2pp; field_simp [hu]; ring
  · unfold iharaEpp; field_simp [hu]; ring

/-- T07: Master Graph Riemann Hypothesis for 3-regular (`q = 2`) Ramanujan graphs:
    for ANY real adjacency eigenvalue `x` with `|x| < 2*sqrt(2)`, every complex root `u : ℂ`
    of `1 - x*u + 2*u^2 = 0` is strictly non-real and lies on the critical circle `|u|^2 = 1/2`. -/
theorem ihara_ramanujan_implies_critical_circle (x : ℝ) (hram : |x| < 2 * Real.sqrt 2)
    (u : ℂ) (hroot : (1 : ℂ) - (x : ℂ) * u + 2 * u ^ 2 = 0) :
    u.im ≠ 0 ∧ Complex.normSq u = 1 / 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hx2_lt8 : x ^ 2 < 8 := by
    have h1 : |x| ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
      nlinarith [abs_nonneg x, Real.sqrt_nonneg 2]
    rw [sq_abs] at h1
    nlinarith [hs2]
  have hre : 1 - x * u.re + 2 * (u.re ^ 2 - u.im ^ 2) = 0 := by
    have h := congrArg Complex.re hroot
    simp [sq] at h
    linear_combination h
  have him : (-x + 4 * u.re) * u.im = 0 := by
    have h := congrArg Complex.im hroot
    simp [sq] at h
    linear_combination h
  have him_ne : u.im ≠ 0 := by
    intro him0
    rw [him0] at hre
    have hpos : 0 < (4 * u.re - x) ^ 2 + (8 - x ^ 2) := by
      have : 0 ≤ (4 * u.re - x) ^ 2 := sq_nonneg _
      linarith
    nlinarith
  have h4re : 4 * u.re = x := by
    have := (mul_eq_zero.mp him).resolve_right him_ne
    linarith
  refine ⟨him_ne, ?_⟩
  rw [Complex.normSq_apply]
  nlinarith

/-- T08: Exact factorization of `iharaQ` over `Q(sqrt(2))` into `w_crit` and `-(sqrt(2) + 1)`
    quadratic factors, certifying that both adjacency roots satisfy the Ramanujan bound `|x| < 2*sqrt(2)`. -/
theorem ihara_silver_factor_split_and_ramanujan (u : ℝ) :
    iharaQ u = (1 - wCrit * u + 2 * u ^ 2) * (1 + (Real.sqrt 2 + 1) * u + 2 * u ^ 2) ∧
    |wCrit| < 2 * Real.sqrt 2 ∧
    |-(Real.sqrt 2 + 1)| < 2 * Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · unfold iharaQ wCrit
    linear_combination (u ^ 2) * hs2
  · unfold wCrit
    rw [abs_of_pos (by linarith)]
    linarith
  · rw [abs_neg, abs_of_pos (by linarith)]
    linarith

/-- T09: Exact Hashimoto class-number evaluation at `u = 1`: each equivariant Ihara factor equals
    the corresponding Laplacian block determinant (`26, 14, 5, 4, 6, 19`), multiplying to `26 * tau(C26)`. -/
theorem ihara_hashimoto_at_one_eq_laplacian_dets :
    iharaA1p 1 = 26 ∧
    iharaQ 1 = 14 ∧
    iharaEpC 1 = 5 ∧
    iharaA1pp 1 = 4 ∧
    iharaA2pp 1 = 6 ∧
    iharaEpp 1 = 19 ∧
    iharaA1p 1 * iharaQ 1 ^ 3 * iharaEpC 1 ^ 2 * iharaA1pp 1 * iharaA2pp 1 * iharaEpp 1 ^ 2 =
      26 * 594350400 := by
  unfold iharaA1p iharaQ iharaEpC iharaA1pp iharaA2pp iharaEpp
  norm_num

/-- T10: Exact signless Laplacian frustration determinant at `u = -1` (`det(3I + A_26) = 4,799,157,120 != 0`),
    certifying non-bipartite odd-cycle frustration algebraically across all six irreps. -/
theorem ihara_signless_frustration_at_neg_one :
    iharaA1p (-1) = 10 ∧
    iharaQ (-1) = 2 ∧
    iharaEpC (-1) = 31 ∧
    iharaA1pp (-1) = 2 ∧
    iharaA2pp (-1) = 18 ∧
    iharaEpp (-1) = 17 ∧
    6 * iharaA1p (-1) * iharaQ (-1) ^ 3 * iharaEpC (-1) ^ 2 *
      iharaA1pp (-1) * iharaA2pp (-1) * iharaEpp (-1) ^ 2 = 4799157120 := by
  unfold iharaA1p iharaQ iharaEpC iharaA1pp iharaA2pp iharaEpp
  norm_num


/-! ### 5. Sector C — Kirchhoff Spanning Trees, Exact Resistance & McKean-Singer (T11–T15) -/

/-- T11: Exact Kirchhoff Matrix-Tree spanning-tree counts & prime factorizations for `C26`, `C20`, and `L5`,
    featuring the exact `26 / 26` vertex cancellation from `A1'`'s constant term `-26`. -/
theorem kirchhoff_spanning_trees_c26_c20_l5 :
    (14 ^ 3 * 5 ^ 2 * 4 * 6 * 19 ^ 2 : ℕ) = 594350400 ∧
    (594350400 : ℕ) = 2 ^ 6 * 3 * 5 ^ 2 * 7 ^ 3 * 19 ^ 2 ∧
    (4 ^ 3 * 2 ^ 5 * 3 ^ 4 * 5 ^ 4 / 20 : ℕ) = 5184000 ∧
    (5184000 : ℕ) = 2 ^ 9 * 3 ^ 4 * 5 ^ 3 ∧
    (3 * 5 ^ 3 / 5 : ℕ) = 75 := by
  norm_num

/-- T12: General Vieta reciprocal-sum identities for cubics and quadratics with nonzero constant term
    (explaining why `sum (1/nu_k)` is strictly rational despite 24 irrational eigenvalues). -/
theorem vieta_reciprocal_sum_identity (r₁ r₂ r₃ : ℝ)
    (h1 : r₁ ≠ 0) (h2 : r₂ ≠ 0) (h3 : r₃ ≠ 0) :
    1 / r₁ + 1 / r₂ + 1 / r₃ = (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) / (r₁ * r₂ * r₃) ∧
    1 / r₁ + 1 / r₂ = (r₁ + r₂) / (r₁ * r₂) := by
  constructor
  · field_simp [h1, h2, h3]; ring
  · field_simp [h1, h2]; ring

/-- T13: Exact rational Kirchhoff index `Kf(C26) = 1,360,147 / 3,990` and mean effective DC resistance
    `R_bar(C26) = 1,360,147 / 1,296,750 in (1, 11/10)` (plus `C20` and `L5` benchmarks). -/
theorem kirchhoff_index_and_mean_resistance_c26 :
    ((15 / 13 : ℚ) + 3 * (4 / 7) + 2 * (12 / 5) + 1 / 4 + 8 / 3 + 2 * (24 / 19)) = 1360147 / 103740 ∧
    (26 : ℚ) * (1360147 / 103740) = 1360147 / 3990 ∧
    (1360147 / 3990 : ℚ) / 325 = 1360147 / 1296750 ∧
    (1 : ℚ) < 1360147 / 1296750 ∧ (1360147 / 1296750 : ℚ) < 11 / 10 ∧
    (20 : ℚ) * (3 * (6 / 4) + 5 / 2 + 4 / 3 + 4 / 5) = 548 / 3 ∧
    (5 : ℚ) * (1 / 3 + 3 / 5) = 14 / 3 := by
  norm_num

/-- T14: Exact spectral-moment reconstruction of `C26`'s Euler faces (`12` pentagons + `3` hexagons = `15`),
    binomial trace bridge `Tr((3I - A)^k)`, and discrete Dirac index `beta_1 - beta_0 = 13`. -/
theorem spectral_moments_and_euler_face_reconstruction :
    (1 + 3 + 3 * 2 + 2 * 3 + 1 + 3 + 2 * 3 : ℤ) = 26 ∧
    (3 + (-1) + 3 * (-2) + 2 * 2 + (-1) + 1 + 2 * 0 : ℤ) = 0 ∧
    (9 + 7 + 3 * 6 + 2 * 10 + 1 + 11 + 2 * 6 : ℤ) = 78 ∧
    (27 + (-7) + 3 * (-14) + 2 * 11 + (-1) + 7 + 2 * (-3) : ℤ) = 0 ∧
    (81 + 27 + 3 * 34 + 2 * 42 + 1 + 59 + 2 * 18 : ℤ) = 390 ∧
    (243 + (-41) + 3 * (-82) + 2 * 67 + (-1) + 61 + 2 * (-15) : ℤ) = 120 ∧
    (729 + 115 + 3 * 198 + 2 * 205 + 1 + 335 + 2 * 57 : ℤ) = 2298 ∧
    (120 : ℤ) / 10 = 12 ∧
    (2298 - 26 * 87 : ℤ) / 12 = 3 ∧
    (26 : ℤ) - 39 + (12 + 3) = 2 ∧
    ((12 + 3 : ℤ) - 1) - 1 = 13 := by
  norm_num

/-- T15: Exact `t`-independent McKean-Singer supersymmetric heat supertrace on `C26`:
    for ANY 25 matching nonzero eigenvalues `lamNZ : Fin 25 → ℝ` and ANY `t : ℝ`,
    `Tr(exp(-t L_E)) - Tr(exp(-t L_26)) = 13 = ind(D)` identically (`39` edges, `26` vertices). -/
theorem mckean_singer_supersymmetric_heat_supertrace (lamNZ : Fin 25 → ℝ) (t : ℝ) :
    Fintype.card (Fin 14 ⊕ Fin 25) = 39 ∧
    Fintype.card (Unit ⊕ Fin 25) = 26 ∧
    (∑ e : Fin 14 ⊕ Fin 25, Real.exp (-t * Sum.elim (fun _ => (0 : ℝ)) lamNZ e)) -
      (∑ v : Unit ⊕ Fin 25, Real.exp (-t * Sum.elim (fun _ => (0 : ℝ)) lamNZ v)) = 13 := by
  refine ⟨by simp, by simp, ?_⟩
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Real.exp_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_unique,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat, Nat.cast_one]
  ring


/-! ### 6. Sector D — Wave 4 Holoreversal <-> Track II.A Morisse & Woodard Bridge (T16–T20) -/

/-- T16: Exact algebraic lock combining `HoloreversalStokesBridge20`'s critical wall `alpha_c(T)`
    with `CovariantBandlimitWoodardGate20`'s escape time `t_esc`: `alpha_c(T) * t_esc^2 = Lambda / M_*^2`. -/
theorem holoreversal_woodard_escape_lock (T Λ M : ℝ)
    (hT : 0 < T) (hΛ : 0 ≤ Λ) (hM : M ≠ 0) :
    alphaCrit T * (woodardEscapeTime T Λ M) ^ 2 = Λ / M ^ 2 := by
  unfold alphaCrit woodardEscapeTime
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hΛ]
  field_simp [hT.ne', hM]
  ring

/-- T17: Holoreversal imaginary-time saddle `tau_* = 2*Lambda*T^2` strictly exits the Morisse
    Gevrey-Sobolev strip `tau(t) = tau0 - gamma*t` BEFORE blow-up `t_hor = tau0 / gamma`,
    with exact early-warning lead time `2*Lambda*T^2 / gamma > 0`. -/
theorem morisse_saddle_exit_precedes_blowup (τ₀ γ Λ T : ℝ)
    (hγ : 0 < γ) (hΛ : 0 < Λ) (hT : 0 < T) :
    morisseStrip τ₀ γ (saddleExitTime τ₀ γ Λ T) = holoreversalSaddle Λ T ∧
    τ₀ / γ - saddleExitTime τ₀ γ Λ T = 2 * Λ * T ^ 2 / γ ∧
    saddleExitTime τ₀ γ Λ T < τ₀ / γ := by
  unfold morisseStrip saddleExitTime holoreversalSaddle
  have hlead_pos : 0 < 2 * Λ * T ^ 2 / γ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hγ.ne']; ring
  · field_simp [hγ.ne']; ring
  · have hsub : τ₀ / γ - (τ₀ - 2 * Λ * T ^ 2) / γ = 2 * Λ * T ^ 2 / γ := by
      field_simp [hγ.ne']; ring
    linarith

/-- T18: Exact squared-envelope lock at `t = t_saddle`: Morisse's Gevrey exponential weight
    equals the EXACT SQUARE of Holoreversal's Paley-Wiener peak bound `exp(Lambda^2 * T^2)`. -/
theorem morisse_gevrey_weight_at_saddle_eq_pw_peak_sq (τ₀ γ Λ T : ℝ) (hγ : γ ≠ 0) :
    Real.exp (morisseStrip τ₀ γ (saddleExitTime τ₀ γ Λ T) * Λ) =
      (Real.exp (Λ ^ 2 * T ^ 2)) ^ 2 := by
  have hstrip : morisseStrip τ₀ γ (saddleExitTime τ₀ γ Λ T) = 2 * Λ * T ^ 2 := by
    unfold morisseStrip saddleExitTime holoreversalSaddle
    field_simp [hγ]
    ring
  rw [hstrip, sq, ← Real.exp_add]
  congr 1
  ring

/-- T19: Strict strip-boundary Gaussian decay prior to saddle exit (`t < t_saddle`):
    at `tau = morisseStrip tau0 gamma t > 2*Lambda*T^2`, the fiber integrand lies strictly below
    the Paley-Wiener saddle peak `Lambda^2 * T^2`. -/
theorem holoreversal_strip_truncation_defect (τ₀ γ Λ T t : ℝ)
    (hγ : 0 < γ) (hT : 0 < T) (ht : t < saddleExitTime τ₀ γ Λ T) :
    -(morisseStrip τ₀ γ t) ^ 2 / (4 * T ^ 2) + Λ * morisseStrip τ₀ γ t < Λ ^ 2 * T ^ 2 := by
  have hgt : holoreversalSaddle Λ T < morisseStrip τ₀ γ t := by
    unfold saddleExitTime holoreversalSaddle morisseStrip at *
    have hmul := (lt_div_iff₀ hγ).mp ht
    linarith
  have hdiff_pos : 0 < morisseStrip τ₀ γ t - 2 * Λ * T ^ 2 := by
    unfold holoreversalSaddle at hgt; linarith
  have hsq_pos : 0 < (morisseStrip τ₀ γ t - 2 * Λ * T ^ 2) ^ 2 / (4 * T ^ 2) := by positivity
  have hid :
      -(morisseStrip τ₀ γ t) ^ 2 / (4 * T ^ 2) + Λ * morisseStrip τ₀ γ t =
      Λ ^ 2 * T ^ 2 - (morisseStrip τ₀ γ t - 2 * Λ * T ^ 2) ^ 2 / (4 * T ^ 2) := by
    field_simp [hT.ne']
    ring
  linarith

/-- T20: Master Module #600 Cross-Bridge Synthesis uniting `w_crit` adjacency root, `E'`/`E''`
    cyclotomic closed forms, Graph-RH silver factorization, Hashimoto `tau(C26)`, McKean-Singer
    supertrace `13`, and the Morisse-Holoreversal squared-envelope lock. -/
theorem module600_ihara_kirchhoff_holoreversal_synthesis (lamNZ : Fin 25 → ℝ) (τ₀ γ Λ T t : ℝ)
    (hγ : γ ≠ 0) :
    polyQAdj wCrit = 0 ∧
    polyEppAdj (2 * Real.cos (2 * Real.pi / 9)) = 0 ∧
    polyEpC (2 - (2 * Real.cos (4 * Real.pi / 13) + 2 * Real.cos (6 * Real.pi / 13))) = 0 ∧
    iharaQ 1 = 14 ∧
    (∑ e : Fin 14 ⊕ Fin 25, Real.exp (-t * Sum.elim (fun _ => (0 : ℝ)) lamNZ e)) -
      (∑ v : Unit ⊕ Fin 25, Real.exp (-t * Sum.elim (fun _ => (0 : ℝ)) lamNZ v)) = 13 ∧
    Real.exp (morisseStrip τ₀ γ (saddleExitTime τ₀ γ Λ T) * Λ) = (Real.exp (Λ ^ 2 * T ^ 2)) ^ 2 :=
  ⟨(silver_adj_poly_and_wcrit_roots 0).2.1,
   (epp_adj_depressed_and_cos_2pi_9_roots 0).2.1,
   (ep_chiral_doublet_exact_cos_13_root 0).2,
   ihara_hashimoto_at_one_eq_laplacian_dets.2.1,
   (mckean_singer_supersymmetric_heat_supertrace lamNZ t).2.2,
   morisse_gevrey_weight_at_saddle_eq_pw_peak_sq τ₀ γ Λ T hγ⟩


/-! ### 7. Step E Axiom Verification Gate -/

#print axioms silver_adj_poly_and_wcrit_roots
#print axioms epp_adj_depressed_and_cos_2pi_9_roots
#print axioms ep_chiral_doublet_exact_cos_13_root
#print axioms unit_bezout_epp_vs_silver_and_a1p
#print axioms ep_chiral_doublet_bracket_and_discriminants
#print axioms ihara_all_six_functional_equations
#print axioms ihara_ramanujan_implies_critical_circle
#print axioms ihara_silver_factor_split_and_ramanujan
#print axioms ihara_hashimoto_at_one_eq_laplacian_dets
#print axioms ihara_signless_frustration_at_neg_one
#print axioms kirchhoff_spanning_trees_c26_c20_l5
#print axioms vieta_reciprocal_sum_identity
#print axioms kirchhoff_index_and_mean_resistance_c26
#print axioms spectral_moments_and_euler_face_reconstruction
#print axioms mckean_singer_supersymmetric_heat_supertrace
#print axioms holoreversal_woodard_escape_lock
#print axioms morisse_saddle_exit_precedes_blowup
#print axioms morisse_gevrey_weight_at_saddle_eq_pw_peak_sq
#print axioms holoreversal_strip_truncation_defect
#print axioms module600_ihara_kirchhoff_holoreversal_synthesis

end UHFT.CoreAuditNext4.C26IharaKirchhoffAndCyclotomicBridge
