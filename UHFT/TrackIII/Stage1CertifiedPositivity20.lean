/-
  UHFT/TrackIII/Stage1CertifiedPositivity20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 Track III (Branch 3B — Trajectory 1: Stage 1 Certified Positivity)
  Status: UNVERIFIED CANDIDATE (STEP D REPAIR) — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Substantive proofs of N x N quadratic-form perturbation stability,
              exact 4 x 4 rational LDL^T/SOS certificates for L(s, chi_{-3}) and L(s, chi_{-4})
              at a = 0.50 (valid over the full eps = 1e-4 entrywise ball), and rigorous
              negative-control refutations of Imitations A, B, and C.
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
  Epistemic Scope:
    Certifies finite-window (4x4 Galerkin) positive-definiteness with rigorous entrywise
    perturbation balls and finite-window refutations of Imitations A/B/C. Does NOT modify
    Frozen Tier I (UHFT/CoreAudit/*) and does NOT claim a proof of GRH/RH.
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.TrackIII.Stage1CertifiedPositivity

/-! ### 1. General N x N Quadratic Forms & 4 x 4 Certified Rational Matrices -/

/-- General N x N real quadratic form `v^T M v` indexed over `Finset.range N`. -/
def quadN (N : ℕ) (M : ℕ → ℕ → ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * M i j * v j

/-- General N-dimensional squared Euclidean norm `||v||^2`. -/
def normSqN (N : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, v i ^ 2

/-- Entrywise perturbation ball `|M i j - Q i j| <= eps` on `Finset.range N`. -/
def InPertBall (N : ℕ) (Q M : ℕ → ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, |M i j - Q i j| ≤ ε

/-- Explicit 4-variable quadratic form evaluator for rational certificates. -/
def quad4 (Q : ℕ → ℕ → ℝ) (v0 v1 v2 v3 : ℝ) : ℝ :=
  Q 0 0 * v0 ^ 2 + Q 1 1 * v1 ^ 2 + Q 2 2 * v2 ^ 2 + Q 3 3 * v3 ^ 2
    + 2 * Q 0 1 * v0 * v1 + 2 * Q 0 2 * v0 * v2 + 2 * Q 0 3 * v0 * v3
    + 2 * Q 1 2 * v1 * v2 + 2 * Q 1 3 * v1 * v3 + 2 * Q 2 3 * v2 * v3

/-- 4x4 rational Galerkin matrix for `L(s, chi_{-3})` at `a = 0.50` (`max_err = 3.85e-5 < 1e-4`). -/
def qChi3_a050 (i j : ℕ) : ℝ :=
  match i, j with
  | 0, 0 => 2362 / 10000  | 0, 1 => -5253 / 10000 | 0, 2 => 955 / 10000   | 0, 3 => -786 / 10000
  | 1, 0 => -5253 / 10000 | 1, 1 => 13869 / 10000 | 1, 2 => 675 / 10000   | 1, 3 => 322 / 10000
  | 2, 0 => 955 / 10000   | 2, 1 => 675 / 10000   | 2, 2 => 16380 / 10000 | 2, 3 => -921 / 10000
  | 3, 0 => -786 / 10000  | 3, 1 => 322 / 10000   | 3, 2 => -921 / 10000  | 3, 3 => 25196 / 10000
  | _, _ => 0

/-- 4x4 rational Galerkin matrix for `L(s, chi_{-4})` at `a = 0.50` (`max_err = 4.10e-5 < 1e-4`). -/
def qChi4_a050 (i j : ℕ) : ℝ :=
  match i, j with
  | 0, 0 => 2231 / 10000  | 0, 1 => -3186 / 10000 | 0, 2 => 1678 / 10000  | 0, 3 => -1138 / 10000
  | 1, 0 => -3186 / 10000 | 1, 1 => 16336 / 10000 | 1, 2 => -1662 / 10000 | 1, 3 => 1248 / 10000
  | 2, 0 => 1678 / 10000  | 2, 1 => -1662 / 10000 | 2, 2 => 22040 / 10000 | 2, 3 => -999 / 10000
  | 3, 0 => -1138 / 10000 | 3, 1 => 1248 / 10000  | 3, 2 => -999 / 10000  | 3, 3 => 25681 / 10000
  | _, _ => 0

/-- 4x4 rational Galerkin matrix for Imitation A (`zeta`, pole removed) at `a = 0.35`. -/
def qImitA_a035 (i j : ℕ) : ℝ :=
  match i, j with
  | 0, 0 => -12379 / 10000 | 0, 1 => -3071 / 10000 | 0, 2 => 1548 / 10000  | 0, 3 => -1006 / 10000
  | 1, 0 => -3071 / 10000  | 1, 1 => 5852 / 10000  | 1, 2 => -1470 / 10000 | 1, 3 => 1057 / 10000
  | 2, 0 => 1548 / 10000   | 2, 1 => -1470 / 10000 | 2, 2 => 11555 / 10000 | 2, 3 => -809 / 10000
  | 3, 0 => -1006 / 10000  | 3, 1 => 1057 / 10000  | 3, 2 => -809 / 10000  | 3, 3 => 15196 / 10000
  | _, _ => 0

/-- 4x4 rational Galerkin matrix for Imitation B (`chi_{-3}`, wrong parity) at `a = 0.50`. -/
def qImitB_a050 (i j : ℕ) : ℝ :=
  match i, j with
  | 0, 0 => -2538 / 10000 | 0, 1 => -5294 / 10000 | 0, 2 => 965 / 10000   | 0, 3 => -791 / 10000
  | 1, 0 => -5294 / 10000 | 1, 1 => 13867 / 10000 | 1, 2 => 676 / 10000   | 1, 3 => 322 / 10000
  | 2, 0 => 965 / 10000   | 2, 1 => 676 / 10000   | 2, 2 => 16380 / 10000 | 2, 3 => -921 / 10000
  | 3, 0 => -791 / 10000  | 3, 1 => 322 / 10000   | 3, 2 => -921 / 10000  | 3, 3 => 25196 / 10000
  | _, _ => 0

/-- 4x4 rational Galerkin matrix for Imitation C (`chi_{-3}`, prime signs flipped) at `a = 0.50`. -/
def qImitC_a050 (i j : ℕ) : ℝ :=
  match i, j with
  | 0, 0 => -3654 / 10000 | 0, 1 => -1119 / 10000 | 0, 2 => 2401 / 10000  | 0, 3 => -1490 / 10000
  | 1, 0 => -1119 / 10000 | 1, 1 => 13049 / 10000 | 1, 2 => -3999 / 10000 | 1, 3 => 2173 / 10000
  | 2, 0 => 2401 / 10000  | 2, 1 => -3999 / 10000 | 2, 2 => 21947 / 10000 | 2, 3 => -1078 / 10000
  | 3, 0 => -1490 / 10000 | 3, 1 => 2173 / 10000  | 3, 2 => -1078 / 10000 | 3, 3 => 20412 / 10000
  | _, _ => 0

/-- Standard basis vector `e0` (constant cosine mode `1 / sqrt(L)`). -/
def vecE0 (i : ℕ) : ℝ := if i = 0 then 1 else 0

/-- Rational negative witness for Imitation A at `a = 0.35`: `(10, 2, -1, 0)`. -/
def witImitA (i : ℕ) : ℝ :=
  match i with | 0 => 10 | 1 => 2 | 2 => -1 | _ => 0

/-- Rational negative witness for Imitation B at `a = 0.50`: `(10, 3, -1, 0)`. -/
def witImitB (i : ℕ) : ℝ :=
  match i with | 0 => 10 | 1 => 3 | 2 => -1 | _ => 0

/-- Rational negative witness for Imitation C at `a = 0.50`: `(10, 0, -1, 1)`. -/
def witImitC (i : ℕ) : ℝ :=
  match i with | 0 => 10 | 1 => 0 | 2 => -1 | 3 => 1 | _ => 0


/-! ### 2. Sector A — General N x N Quadratic Form & Perturbation Stability (6 Theorems) -/

/-- T01: Quadratic form additivity `v^T (A + B) v = v^T A v + v^T B v`. -/
theorem quadN_add (N : ℕ) (A B : ℕ → ℕ → ℝ) (v : ℕ → ℝ) :
    quadN N (fun i j => A i j + B i j) v = quadN N A v + quadN N B v := by
  unfold quadN
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- T02: Exact N-dimensional L1-vs-L2 Cauchy–Schwarz inequality `(sum |v_i|)^2 <= N * sum v_i^2`. -/
theorem l1_sq_le_n_mul_l2_sq (N : ℕ) (v : ℕ → ℝ) :
    (∑ i ∈ Finset.range N, |v i|) ^ 2 ≤ (N : ℝ) * normSqN N v := by
  have h0 : 0 ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (|v i| - |v j|) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (|v i| - |v j|) ^ 2) =
        2 * (N : ℝ) * normSqN N v - 2 * (∑ i ∈ Finset.range N, |v i|) ^ 2 := by
    have hstep :
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (|v i| - |v j|) ^ 2) =
          (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i ^ 2)
            - 2 * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, |v i| * |v j|)
            + (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v j ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        (|v i| - |v j|) ^ 2 = |v i| ^ 2 - 2 * (|v i| * |v j|) + |v j| ^ 2 := by ring
        _ = v i ^ 2 - 2 * (|v i| * |v j|) + v j ^ 2 := by rw [sq_abs, sq_abs]
    rw [hstep]
    have h1 : (∑ i ∈ Finset.range N, ∑ _j ∈ Finset.range N, v i ^ 2) = (N : ℝ) * normSqN N v := by
      unfold normSqN
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have h2 : (∑ _i ∈ Finset.range N, ∑ j ∈ Finset.range N, v j ^ 2) = (N : ℝ) * normSqN N v := by
      unfold normSqN
      simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, |v i| * |v j|) =
        (∑ i ∈ Finset.range N, |v i|) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  linarith

/-- T03: Exact entrywise perturbation bound `|v^T M v - v^T Q v| <= N * eps * ||v||^2`. -/
theorem quadN_perturbation_bound (N : ℕ) (Q M : ℕ → ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hball : InPertBall N Q M ε) (v : ℕ → ℝ) :
    |quadN N M v - quadN N Q v| ≤ (N : ℝ) * ε * normSqN N v := by
  have hdiff : quadN N M v - quadN N Q v =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * (M i j - Q i j) * v j := by
    unfold quadN
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdiff]
  have htri1 :
      |∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * (M i j - Q i j) * v j| ≤
        ∑ i ∈ Finset.range N, |∑ j ∈ Finset.range N, v i * (M i j - Q i j) * v j| :=
    Finset.abs_sum_le_sum_abs _ _
  have htri2 :
      (∑ i ∈ Finset.range N, |∑ j ∈ Finset.range N, v i * (M i j - Q i j) * v j|) ≤
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ε * (|v i| * |v j|) := by
    refine Finset.sum_le_sum fun i hi => ?_
    calc
      |∑ j ∈ Finset.range N, v i * (M i j - Q i j) * v j|
          ≤ ∑ j ∈ Finset.range N, |v i * (M i j - Q i j) * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range N, ε * (|v i| * |v j|) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul, abs_mul]
        have hle := hball i hi j hj
        have hprod : 0 ≤ |v i| * |v j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        nlinarith
  have hfactor :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ε * (|v i| * |v j|)) =
        ε * (∑ i ∈ Finset.range N, |v i|) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hcs := l1_sq_le_n_mul_l2_sq N v
  have hmul : ε * (∑ i ∈ Finset.range N, |v i|) ^ 2 ≤ ε * ((N : ℝ) * normSqN N v) :=
    mul_le_mul_of_nonneg_left hcs hε
  linarith

/-- T04: Perturbation transfer of strict positive-definiteness across an entrywise ball. -/
theorem quadN_pd_perturbation_transfer (N : ℕ) (Q M : ℕ → ℕ → ℝ) (δ ε : ℝ) (hε : 0 ≤ ε)
    (hball : InPertBall N Q M ε)
    (hQ : ∀ v : ℕ → ℝ, δ * normSqN N v ≤ quadN N Q v) (v : ℕ → ℝ) :
    (δ - (N : ℝ) * ε) * normSqN N v ≤ quadN N M v := by
  have h1 := quadN_perturbation_bound N Q M ε hε hball v
  have h2 := (abs_le.mp h1).1
  have h3 := hQ v
  linarith

/-- T05: Exact expansion of `quadN 4 Q v` to `quad4 Q (v 0) (v 1) (v 2) (v 3)` for symmetric `Q`. -/
theorem quadN_four_eq_quad4 (Q : ℕ → ℕ → ℝ)
    (hsym : ∀ i j, i < 4 → j < 4 → Q i j = Q j i) (v : ℕ → ℝ) :
    quadN 4 Q v = quad4 Q (v 0) (v 1) (v 2) (v 3) := by
  unfold quadN quad4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h10 : Q 1 0 = Q 0 1 := hsym 1 0 (by norm_num) (by norm_num)
  have h20 : Q 2 0 = Q 0 2 := hsym 2 0 (by norm_num) (by norm_num)
  have h30 : Q 3 0 = Q 0 3 := hsym 3 0 (by norm_num) (by norm_num)
  have h21 : Q 2 1 = Q 1 2 := hsym 2 1 (by norm_num) (by norm_num)
  have h31 : Q 3 1 = Q 1 3 := hsym 3 1 (by norm_num) (by norm_num)
  have h32 : Q 3 2 = Q 2 3 := hsym 3 2 (by norm_num) (by norm_num)
  rw [h10, h20, h30, h21, h31, h32]
  ring

/-- T06: General `L D L^T` quadratic-form positivity theorem for any `N` and nonnegative pivots `D`. -/
theorem ldlt_quad_nonneg (N : ℕ) (L : ℕ → ℕ → ℝ) (D : ℕ → ℝ)
    (hD : ∀ k ∈ Finset.range N, 0 ≤ D k) (v : ℕ → ℝ) :
    0 ≤ ∑ k ∈ Finset.range N, D k * (∑ i ∈ Finset.range N, L i k * v i) ^ 2 :=
  Finset.sum_nonneg fun k hk => mul_nonneg (hD k hk) (sq_nonneg _)


/-! ### 3. Sector B — Certified Positivity for `L(s, chi_{-3})` and `L(s, chi_{-4})` at `a = 0.50` (6 Theorems) -/

/-- T07: Exact 4x4 SOS certificate for `L(s, chi_{-3})` at `a = 0.50` (`delta = 3/200 = 0.015`). -/
theorem chi3_a050_rational_sos_lower_bound (v0 v1 v2 v3 : ℝ) :
    (3 / 200 : ℝ) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) ≤ quad4 qChi3_a050 v0 v1 v2 v3 := by
  have hsos :
      quad4 qChi3_a050 v0 v1 v2 v3 - (3 / 200 : ℝ) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) =
      (1081 / 5000 : ℝ) * (v0 + (-24297 / 10000 : ℝ) * v1 + (4417 / 10000 : ℝ) * v2 + (-909 / 2500 : ℝ) * v3) ^ 2
      + (453 / 5000 : ℝ) * (v1 + (8267 / 2500 : ℝ) * v2 + (-2191 / 1250 : ℝ) * v3) ^ 2
      + (5853 / 10000 : ℝ) * (v2 + (799 / 1000 : ℝ) * v3) ^ 2
      + (18191 / 10000 : ℝ) * (v3) ^ 2
      + (57 / 50000000 : ℝ) * (v0 + v1) ^ 2
      + (223 / 50000000 : ℝ) * (v0 + v2) ^ 2
      + (129 / 12500000 : ℝ) * (v0 + v3) ^ 2
      + (35283231 / 500000000000 : ℝ) * (v1 - v2) ^ 2
      + (523187 / 125000000000 : ℝ) * (v1 + v3) ^ 2
      + (12435921 / 125000000000 : ℝ) * (v2 + v3) ^ 2
      + (62301 / 12500000 : ℝ) * v0 ^ 2
      + (612491023 / 125000000000 : ℝ) * v1 ^ 2
      + (580098601 / 125000000000 : ℝ) * v2 ^ 2
      + (239804959 / 50000000000 : ℝ) * v3 ^ 2 := by
    simp only [quad4, qChi3_a050]
    ring
  have hnn : 0 ≤ quad4 qChi3_a050 v0 v1 v2 v3 - (3 / 200 : ℝ) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by
    rw [hsos]
    positivity
  linarith

/-- T08: Certified 4x4 Galerkin lower bound on `quadN 4 qChi3_a050`. -/
theorem chi3_a050_quadN_lower_bound (v : ℕ → ℝ) :
    (3 / 200 : ℝ) * normSqN 4 v ≤ quadN 4 qChi3_a050 v := by
  have hsym : ∀ i j, i < 4 → j < 4 → qChi3_a050 i j = qChi3_a050 j i := by
    intro i j hi hj
    interval_cases i <;> interval_cases j <;> rfl
  rw [quadN_four_eq_quad4 qChi3_a050 hsym v]
  have hn : normSqN 4 v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    unfold normSqN
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hn]
  exact chi3_a050_rational_sos_lower_bound (v 0) (v 1) (v 2) (v 3)

/-- T09: Ball-certified strict positivity of `L(s, chi_{-3})` at `a = 0.50` (`eps = 1e-4`). -/
theorem chi3_a050_ball_certified_pd (M : ℕ → ℕ → ℝ)
    (hball : InPertBall 4 qChi3_a050 M (1 / 10000)) (v : ℕ → ℝ) :
    (146 / 10000 : ℝ) * normSqN 4 v ≤ quadN 4 M v := by
  have h := quadN_pd_perturbation_transfer 4 qChi3_a050 M (3 / 200) (1 / 10000)
    (by norm_num) hball chi3_a050_quadN_lower_bound v
  have hcoeff : (3 / 200 : ℝ) - ((4 : ℕ) : ℝ) * (1 / 10000 : ℝ) = 146 / 10000 := by norm_num
  rwa [hcoeff] at h

/-- T10: Exact 4x4 SOS certificate for `L(s, chi_{-4})` at `a = 0.50` (`delta = 9/100 = 0.090`). -/
theorem chi4_a050_rational_sos_lower_bound (v0 v1 v2 v3 : ℝ) :
    (9 / 100 : ℝ) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) ≤ quad4 qChi4_a050 v0 v1 v2 v3 := by
  have hsos :
      quad4 qChi4_a050 v0 v1 v2 v3 - (9 / 100 : ℝ) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) =
      (1231 / 10000 : ℝ) * (v0 + (-25881 / 10000 : ℝ) * v1 + (13631 / 10000 : ℝ) * v2 + (-1849 / 2000 : ℝ) * v3) ^ 2
      + (709 / 1000 : ℝ) * (v1 + (3781 / 10000 : ℝ) * v2 + (-1197 / 5000 : ℝ) * v3) ^ 2
      + (17739 / 10000 : ℝ) * (v2 + (673 / 10000 : ℝ) * v3) ^ 2
      + (11571 / 5000 : ℝ) * (v3) ^ 2
      + (489 / 100000000 : ℝ) * (v0 - v1) ^ 2
      + (239 / 100000000 : ℝ) * (v0 + v2) ^ 2
      + (119 / 20000000 : ℝ) * (v0 + v3) ^ 2
      + (4094441 / 1000000000000 : ℝ) * (v1 + v2) ^ 2
      + (1315839 / 200000000000 : ℝ) * (v1 - v3) ^ 2
      + (4414541 / 200000000000 : ℝ) * (v2 + v3) ^ 2
      + (998677 / 100000000 : ℝ) * v0 ^ 2
      + (10028432173 / 1000000000000 : ℝ) * v1 ^ 2
      + (9988157173 / 1000000000000 : ℝ) * v2 ^ 2
      + (4991413277 / 500000000000 : ℝ) * v3 ^ 2 := by
    simp only [quad4, qChi4_a050]
    ring
  have hnn : 0 ≤ quad4 qChi4_a050 v0 v1 v2 v3 - (9 / 100 : ℝ) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by
    rw [hsos]
    positivity
  linarith

/-- T11: Certified 4x4 Galerkin lower bound on `quadN 4 qChi4_a050`. -/
theorem chi4_a050_quadN_lower_bound (v : ℕ → ℝ) :
    (9 / 100 : ℝ) * normSqN 4 v ≤ quadN 4 qChi4_a050 v := by
  have hsym : ∀ i j, i < 4 → j < 4 → qChi4_a050 i j = qChi4_a050 j i := by
    intro i j hi hj
    interval_cases i <;> interval_cases j <;> rfl
  rw [quadN_four_eq_quad4 qChi4_a050 hsym v]
  have hn : normSqN 4 v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    unfold normSqN
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hn]
  exact chi4_a050_rational_sos_lower_bound (v 0) (v 1) (v 2) (v 3)

/-- T12: Ball-certified strict positivity of `L(s, chi_{-4})` at `a = 0.50` (`eps = 1e-4`). -/
theorem chi4_a050_ball_certified_pd (M : ℕ → ℕ → ℝ)
    (hball : InPertBall 4 qChi4_a050 M (1 / 10000)) (v : ℕ → ℝ) :
    (896 / 10000 : ℝ) * normSqN 4 v ≤ quadN 4 M v := by
  have h := quadN_pd_perturbation_transfer 4 qChi4_a050 M (9 / 100) (1 / 10000)
    (by norm_num) hball chi4_a050_quadN_lower_bound v
  have hcoeff : (9 / 100 : ℝ) - ((4 : ℕ) : ℝ) * (1 / 10000 : ℝ) = 896 / 10000 := by norm_num
  rwa [hcoeff] at h


/-! ### 4. Sector C — Certified Refutations of Imitations A, B, and C (8 Theorems) -/

/-- T13: Imitation A (`a = 0.35`, pole removed) fails Weil positivity already on `e0`. -/
theorem imitA_a035_e0_refutation (M : ℕ → ℕ → ℝ)
    (hball : InPertBall 4 qImitA_a035 M (1 / 10000)) :
    quadN 4 M vecE0 ≤ -(12375 / 10000 : ℝ) ∧ quadN 4 M vecE0 < 0 := by
  have hq : quadN 4 qImitA_a035 vecE0 = -(12379 / 10000 : ℝ) := by
    simp [quadN, qImitA_a035, vecE0, Finset.sum_range_succ]
  have hn : normSqN 4 vecE0 = 1 := by
    simp [normSqN, vecE0, Finset.sum_range_succ]
  have hp := (abs_le.mp (quadN_perturbation_bound 4 qImitA_a035 M (1 / 10000) (by norm_num) hball vecE0)).2
  rw [hq, hn] at hp
  have hcast : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
  rw [hcast] at hp
  constructor <;> linarith

/-- T14: Imitation A (`a = 0.35`) sharpened rational witness `(10, 2, -1, 0)` beats `-1.28` Rayleigh quotient. -/
theorem imitA_a035_optimal_witness_refutation (M : ℕ → ℕ → ℝ)
    (hball : InPertBall 4 qImitA_a035 M (1 / 10000)) :
    quadN 4 M witImitA < -(128 / 100 : ℝ) * normSqN 4 witImitA := by
  have hq : quadN 4 qImitA_a035 witImitA = (-1350857 / 10000 : ℝ) := by
    simp [quadN, qImitA_a035, witImitA, Finset.sum_range_succ]
    norm_num
  have hn : normSqN 4 witImitA = 105 := by
    simp [normSqN, witImitA, Finset.sum_range_succ]
    norm_num
  have hp := (abs_le.mp (quadN_perturbation_bound 4 qImitA_a035 M (1 / 10000) (by norm_num) hball witImitA)).2
  rw [hq, hn] at hp
  have hcast : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
  rw [hcast] at hp
  rw [hn]
  linarith

/-- T15: Imitation B (`a = 0.50`, wrong parity on `chi_{-3}`) fails Weil positivity on `e0`. -/
theorem imitB_a050_e0_refutation (M : ℕ → ℕ → ℝ)
    (hball : InPertBall 4 qImitB_a050 M (1 / 10000)) :
    quadN 4 M vecE0 ≤ -(2534 / 10000 : ℝ) ∧ quadN 4 M vecE0 < 0 := by
  have hq : quadN 4 qImitB_a050 vecE0 = -(2538 / 10000 : ℝ) := by
    simp [quadN, qImitB_a050, vecE0, Finset.sum_range_succ]
  have hn : normSqN 4 vecE0 = 1 := by
    simp [normSqN, vecE0, Finset.sum_range_succ]
  have hp := (abs_le.mp (quadN_perturbation_bound 4 qImitB_a050 M (1 / 10000) (by norm_num) hball vecE0)).2
  rw [hq, hn] at hp
  have hcast : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
  rw [hcast] at hp
  constructor <;> linarith

/-- T16: Imitation B (`a = 0.50`) sharpened rational witness `(10, 3, -1, 0)` beats `-0.41` Rayleigh quotient. -/
theorem imitB_a050_optimal_witness_refutation (M : ℕ → ℕ → ℝ)
    (hball : InPertBall 4 qImitB_a050 M (1 / 10000)) :
    quadN 4 M witImitB < -(41 / 100 : ℝ) * normSqN 4 witImitB := by
  have hq : quadN 4 qImitB_a050 witImitB = (-453613 / 10000 : ℝ) := by
    simp [quadN, qImitB_a050, witImitB, Finset.sum_range_succ]
    norm_num
  have hn : normSqN 4 witImitB = 110 := by
    simp [normSqN, witImitB, Finset.sum_range_succ]
    norm_num
  have hp := (abs_le.mp (quadN_perturbation_bound 4 qImitB_a050 M (1 / 10000) (by norm_num) hball witImitB)).2
  rw [hq, hn] at hp
  have hcast : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
  rw [hcast] at hp
  rw [hn]
  linarith

/-- T17: Imitation C (`a = 0.50`, prime signs flipped) fails Weil positivity on `e0`. -/
theorem imitC_a050_e0_refutation (M : ℕ → ℕ → ℝ)
    (hball : InPertBall 4 qImitC_a050 M (1 / 10000)) :
    quadN 4 M vecE0 ≤ -(3650 / 10000 : ℝ) ∧ quadN 4 M vecE0 < 0 := by
  have hq : quadN 4 qImitC_a050 vecE0 = -(3654 / 10000 : ℝ) := by
    simp [quadN, qImitC_a050, vecE0, Finset.sum_range_succ]
  have hn : normSqN 4 vecE0 = 1 := by
    simp [normSqN, vecE0, Finset.sum_range_succ]
  have hp := (abs_le.mp (quadN_perturbation_bound 4 qImitC_a050 M (1 / 10000) (by norm_num) hball vecE0)).2
  rw [hq, hn] at hp
  have hcast : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
  rw [hcast] at hp
  constructor <;> linarith

/-- T18: Imitation C (`a = 0.50`) sharpened rational witness `(10, 0, -1, 1)` beats `-0.39` Rayleigh quotient. -/
theorem imitC_a050_optimal_witness_refutation (M : ℕ → ℕ → ℝ)
    (hball : InPertBall 4 qImitC_a050 M (1 / 10000)) :
    quadN 4 M witImitC < -(39 / 100 : ℝ) * normSqN 4 witImitC := by
  have hq : quadN 4 qImitC_a050 witImitC = (-79741 / 2000 : ℝ) := by
    simp [quadN, qImitC_a050, witImitC, Finset.sum_range_succ]
    norm_num
  have hn : normSqN 4 witImitC = 102 := by
    simp [normSqN, witImitC, Finset.sum_range_succ]
    norm_num
  have hp := (abs_le.mp (quadN_perturbation_bound 4 qImitC_a050 M (1 / 10000) (by norm_num) hball witImitC)).2
  rw [hq, hn] at hp
  have hcast : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
  rw [hcast] at hp
  rw [hn]
  linarith

/-- T19: Strict separation — every ball-certified `chi_{-3}` operator dominates every Imitation B operator on `e0`. -/
theorem chi3_strictly_dominates_imitB_on_e0 (M3 MB : ℕ → ℕ → ℝ)
    (h3 : InPertBall 4 qChi3_a050 M3 (1 / 10000))
    (hB : InPertBall 4 qImitB_a050 MB (1 / 10000)) :
    quadN 4 MB vecE0 < 0 ∧ 0 < quadN 4 M3 vecE0 := by
  have hB_neg := (imitB_a050_e0_refutation MB hB).2
  have h3_pos := chi3_a050_ball_certified_pd M3 h3 vecE0
  have hn : normSqN 4 vecE0 = 1 := by
    simp [normSqN, vecE0, Finset.sum_range_succ]
  rw [hn] at h3_pos
  exact ⟨hB_neg, by linarith⟩

/-- T20: Strict positive-definiteness (`v != 0 -> 0 < quadN 4 M v`) for both `chi_{-3}` and `chi_{-4}` balls. -/
theorem stage1_nonzero_strict_pd (M3 M4 : ℕ → ℕ → ℝ)
    (h3 : InPertBall 4 qChi3_a050 M3 (1 / 10000))
    (h4 : InPertBall 4 qChi4_a050 M4 (1 / 10000))
    (v : ℕ → ℝ) (hv : 0 < normSqN 4 v) :
    0 < quadN 4 M3 v ∧ 0 < quadN 4 M4 v := by
  have hb3 := chi3_a050_ball_certified_pd M3 h3 v
  have hb4 := chi4_a050_ball_certified_pd M4 h4 v
  exact ⟨by linarith, by linarith⟩


/-! ### 5. Step E Axiom Verification Gate -/

#print axioms quadN_add
#print axioms l1_sq_le_n_mul_l2_sq
#print axioms quadN_perturbation_bound
#print axioms quadN_pd_perturbation_transfer
#print axioms quadN_four_eq_quad4
#print axioms ldlt_quad_nonneg
#print axioms chi3_a050_rational_sos_lower_bound
#print axioms chi3_a050_quadN_lower_bound
#print axioms chi3_a050_ball_certified_pd
#print axioms chi4_a050_rational_sos_lower_bound
#print axioms chi4_a050_quadN_lower_bound
#print axioms chi4_a050_ball_certified_pd
#print axioms imitA_a035_e0_refutation
#print axioms imitA_a035_optimal_witness_refutation
#print axioms imitB_a050_e0_refutation
#print axioms imitB_a050_optimal_witness_refutation
#print axioms imitC_a050_e0_refutation
#print axioms imitC_a050_optimal_witness_refutation
#print axioms chi3_strictly_dominates_imitB_on_e0
#print axioms stage1_nonzero_strict_pd

end UHFT.TrackIII.Stage1CertifiedPositivity
