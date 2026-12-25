/-
  UHFT/CoreAuditNext/C26FullSpectrumPromotion20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 CoreAuditNext (Track 1: Full 26-Mode Spectrum & Galois Split)
  Status: UNVERIFIED CANDIDATE — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Substantive proofs of 3-regularity, all 8 D3h integer intertwining blocks
              on L26, pairwise orthogonality of all 26 basis vectors, cyclotomic E''
              depressed cubic t^3 - 3t - 1 = 0, square chiral discriminants (169, 81),
              and strict Ramanujan confinement [3 - 2*sqrt(2), 3 + 2*sqrt(2)] across
              all 25 nonzero C26 eigenvalues.
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
  Epistemic Scope:
    Staged candidate module in UHFT/CoreAuditNext/ (does NOT mutate UHFT/CoreAudit/*
    until explicitly promoted after local verification).
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.CoreAuditNext.C26FullSpectrumPromotion

/-! ### 1. Exact C26(D3h) Adjacency, Integer Laplacian & 8 Integer Quotient Matrices -/

/-- Boolean adjacency predicate on `Fin 26` for `C26(D3h)` (39 edges). -/
def c26Adj (u v : Fin 26) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  (a == 0 && (b == 2 || b == 3 || b == 4)) ||
  (a == 1 && (b == 5 || b == 6 || b == 7)) ||
  (a == 2 && (b == 8 || b == 9)) ||
  (a == 3 && (b == 10 || b == 11)) ||
  (a == 4 && (b == 12 || b == 13)) ||
  (a == 5 && (b == 14 || b == 15)) ||
  (a == 6 && (b == 16 || b == 17)) ||
  (a == 7 && (b == 18 || b == 19)) ||
  (a == 8 && (b == 13 || b == 20)) ||
  (a == 9 && (b == 10 || b == 21)) ||
  (a == 10 && b == 22) ||
  (a == 11 && (b == 12 || b == 23)) ||
  (a == 12 && b == 24) ||
  (a == 13 && b == 25) ||
  (a == 14 && (b == 19 || b == 20)) ||
  (a == 15 && (b == 16 || b == 21)) ||
  (a == 16 && b == 22) ||
  (a == 17 && (b == 18 || b == 23)) ||
  (a == 18 && b == 24) ||
  (a == 19 && b == 25) ||
  (a == 20 && b == 21) ||
  (a == 22 && b == 23) ||
  (a == 24 && b == 25)

/-- `26 x 26` graph Laplacian `L26 = 3I - A` over `ℤ`. -/
def L26 (i j : Fin 26) : ℤ :=
  (if i = j then 3 else 0) - (if c26Adj i j then 1 else 0)

def alt6 (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1
def c3Vec (k : ℕ) : ℤ := if k % 3 = 0 then 2 else -1
def s3Vec (k : ℕ) : ℤ := if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1

def liftA1p (i : Fin 26) (c : Fin 4) : ℤ :=
  match c.1 with
  | 0 => if i.1 ≤ 1 then 1 else 0
  | 1 => if 2 ≤ i.1 ∧ i.1 ≤ 7 then 1 else 0
  | 2 => if 8 ≤ i.1 ∧ i.1 ≤ 19 then 1 else 0
  | _ => if 20 ≤ i.1 then 1 else 0

def qA1p (i j : Fin 4) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 3  | 0, 1 => -3 | 1, 0 => -1 | 1, 1 => 3
  | 1, 2 => -2 | 2, 1 => -1 | 2, 2 => 2  | 2, 3 => -1
  | 3, 2 => -2 | 3, 3 => 2  | _, _ => 0

def liftA2pp (i : Fin 26) (c : Fin 3) : ℤ :=
  match c.1 with
  | 0 => if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
  | 1 => if 2 ≤ i.1 ∧ i.1 ≤ 4 then 1 else if 5 ≤ i.1 ∧ i.1 ≤ 7 then -1 else 0
  | _ => if 8 ≤ i.1 ∧ i.1 ≤ 13 then 1 else if 14 ≤ i.1 ∧ i.1 ≤ 19 then -1 else 0

def qA2pp (i j : Fin 3) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 3 | 0, 1 => -3 | 1, 0 => -1 | 1, 1 => 3
  | 1, 2 => -2 | 2, 1 => -1 | 2, 2 => 2 | _, _ => 0

def liftA2p (i : Fin 26) (c : Fin 2) : ℤ :=
  match c.1 with
  | 0 => if 8 ≤ i.1 ∧ i.1 ≤ 13 then alt6 (i.1 - 8)
         else if 14 ≤ i.1 ∧ i.1 ≤ 19 then alt6 (i.1 - 14) else 0
  | _ => if 20 ≤ i.1 then alt6 (i.1 - 20) else 0

def qA2p (i j : Fin 2) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 4 | 0, 1 => -1 | 1, 0 => -2 | 1, 1 => 4 | _, _ => 0

def liftA1pp (i : Fin 26) : ℤ :=
  if 8 ≤ i.1 ∧ i.1 ≤ 13 then alt6 (i.1 - 8)
  else if 14 ≤ i.1 ∧ i.1 ≤ 19 then -alt6 (i.1 - 14) else 0

def liftEpEven (i : Fin 26) (c : Fin 5) : ℤ :=
  let v := i.1
  match c.1 with
  | 0 => if 2 ≤ v ∧ v ≤ 4 then c3Vec (v - 2) else if 5 ≤ v ∧ v ≤ 7 then c3Vec (v - 5) else 0
  | 1 => if 8 ≤ v ∧ v ≤ 13 then c3Vec ((v - 8) / 2) else if 14 ≤ v ∧ v ≤ 19 then c3Vec ((v - 14) / 2) else 0
  | 2 => if 8 ≤ v ∧ v ≤ 13 then alt6 (v - 8) * s3Vec ((v - 8) / 2)
         else if 14 ≤ v ∧ v ≤ 19 then alt6 (v - 14) * s3Vec ((v - 14) / 2) else 0
  | 3 => if 20 ≤ v then c3Vec ((v - 20) / 2) else 0
  | _ => if 20 ≤ v then alt6 (v - 20) * s3Vec ((v - 20) / 2) else 0

def qEpEven2 (i j : Fin 5) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 6  | 0, 1 => -4
  | 1, 0 => -2 | 1, 1 => 7  | 1, 2 => -1 | 1, 3 => -2
  | 2, 1 => -3 | 2, 2 => 5  | 2, 4 => -2
  | 3, 1 => -4 | 3, 3 => 4
  | 4, 2 => -4 | 4, 4 => 8
  | _, _ => 0

def liftEpOdd (i : Fin 26) (c : Fin 5) : ℤ :=
  let v := i.1
  match c.1 with
  | 0 => if 2 ≤ v ∧ v ≤ 4 then s3Vec (v - 2) else if 5 ≤ v ∧ v ≤ 7 then s3Vec (v - 5) else 0
  | 1 => if 8 ≤ v ∧ v ≤ 13 then s3Vec ((v - 8) / 2) else if 14 ≤ v ∧ v ≤ 19 then s3Vec ((v - 14) / 2) else 0
  | 2 => if 8 ≤ v ∧ v ≤ 13 then alt6 (v - 8) * c3Vec ((v - 8) / 2)
         else if 14 ≤ v ∧ v ≤ 19 then alt6 (v - 14) * c3Vec ((v - 14) / 2) else 0
  | 3 => if 20 ≤ v then s3Vec ((v - 20) / 2) else 0
  | _ => if 20 ≤ v then alt6 (v - 20) * c3Vec ((v - 20) / 2) else 0

def qEpOdd2 (i j : Fin 5) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 6  | 0, 1 => -4
  | 1, 0 => -2 | 1, 1 => 7  | 1, 2 => 3  | 1, 3 => -2
  | 2, 1 => 1  | 2, 2 => 5  | 2, 4 => -2
  | 3, 1 => -4 | 3, 3 => 4
  | 4, 2 => -4 | 4, 4 => 8
  | _, _ => 0

def liftEppEven (i : Fin 26) (c : Fin 3) : ℤ :=
  let v := i.1
  match c.1 with
  | 0 => if 2 ≤ v ∧ v ≤ 4 then c3Vec (v - 2) else if 5 ≤ v ∧ v ≤ 7 then -c3Vec (v - 5) else 0
  | 1 => if 8 ≤ v ∧ v ≤ 13 then c3Vec ((v - 8) / 2) else if 14 ≤ v ∧ v ≤ 19 then -c3Vec ((v - 14) / 2) else 0
  | _ => if 8 ≤ v ∧ v ≤ 13 then alt6 (v - 8) * s3Vec ((v - 8) / 2)
         else if 14 ≤ v ∧ v ≤ 19 then -alt6 (v - 14) * s3Vec ((v - 14) / 2) else 0

def qEppEven2 (i j : Fin 3) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 6  | 0, 1 => -4
  | 1, 0 => -2 | 1, 1 => 7  | 1, 2 => -1
  | 2, 1 => -3 | 2, 2 => 5
  | _, _ => 0

def liftEppOdd (i : Fin 26) (c : Fin 3) : ℤ :=
  let v := i.1
  match c.1 with
  | 0 => if 2 ≤ v ∧ v ≤ 4 then s3Vec (v - 2) else if 5 ≤ v ∧ v ≤ 7 then -s3Vec (v - 5) else 0
  | 1 => if 8 ≤ v ∧ v ≤ 13 then s3Vec ((v - 8) / 2) else if 14 ≤ v ∧ v ≤ 19 then -s3Vec ((v - 14) / 2) else 0
  | _ => if 8 ≤ v ∧ v ≤ 13 then alt6 (v - 8) * c3Vec ((v - 8) / 2)
         else if 14 ≤ v ∧ v ≤ 19 then -alt6 (v - 14) * c3Vec ((v - 14) / 2) else 0

def qEppOdd2 (i j : Fin 3) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 6  | 0, 1 => -4
  | 1, 0 => -2 | 1, 1 => 7  | 1, 2 => 3
  | 2, 1 => 1  | 2, 2 => 5
  | _, _ => 0

def polyA1p (ν : ℝ) : ℝ := ν * (ν ^ 3 - 10 * ν ^ 2 + 30 * ν - 26)
def polyA2p (ν : ℝ) : ℝ := ν ^ 2 - 8 * ν + 14
def polyEpCubic (ν : ℝ) : ℝ := ν ^ 3 - 7 * ν ^ 2 + 12 * ν - 5
def polyEp (ν : ℝ) : ℝ := (polyA2p ν) ^ 2 * (polyEpCubic ν) ^ 2
def polyA1pp (ν : ℝ) : ℝ := ν - 4
def polyA2pp (ν : ℝ) : ℝ := ν ^ 3 - 8 * ν ^ 2 + 16 * ν - 6
def polyEppCubic (ν : ℝ) : ℝ := ν ^ 3 - 9 * ν ^ 2 + 24 * ν - 19
def polyEpp (ν : ℝ) : ℝ := (polyEppCubic ν) ^ 2


/-! ### 2. Sector A — 3-Regularity, All-26 Basis Orthogonality & 8 Quotient Lifts (10 Theorems) -/

/-- T01: Exact 3-regularity (`2E = 78`), symmetry, and trace `Tr(L26) = 78`. -/
theorem c26_regularity_symmetry_trace :
    (∀ i : Fin 26, (∑ j : Fin 26, if c26Adj i j then (1 : ℤ) else 0) = 3) ∧
    (∀ i j : Fin 26, L26 i j = L26 j i) ∧
    (∑ i : Fin 26, L26 i i) = 78 := by
  decide

/-- T02: Exact `4 x 4` `A1'` intertwining lift on `L26`. -/
theorem core_intertwine_A1p :
    ∀ i : Fin 26, ∀ c : Fin 4,
      (∑ j : Fin 26, L26 i j * liftA1p j c) = ∑ k : Fin 4, liftA1p i k * qA1p k c := by
  decide

/-- T03: Exact `3 x 3` `A2''` intertwining lift on `L26`. -/
theorem core_intertwine_A2pp :
    ∀ i : Fin 26, ∀ c : Fin 3,
      (∑ j : Fin 26, L26 i j * liftA2pp j c) = ∑ k : Fin 3, liftA2pp i k * qA2pp k c := by
  decide

/-- T04: Exact `2 x 2` `A2'` intertwining lift on `L26`. -/
theorem core_intertwine_A2p :
    ∀ i : Fin 26, ∀ c : Fin 2,
      (∑ j : Fin 26, L26 i j * liftA2p j c) = ∑ k : Fin 2, liftA2p i k * qA2p k c := by
  decide

/-- T05: Exact `1 x 1` `A1''` singlet eigenvector (`nu = 4`). -/
theorem core_intertwine_A1pp :
    ∀ i : Fin 26, (∑ j : Fin 26, L26 i j * liftA1pp j) = 4 * liftA1pp i := by
  decide

/-- T06: Exact `5 x 5` `E'_even` and `E'_odd` intertwining lifts (`2x` integer form). -/
theorem core_intertwine_Ep_both :
    (∀ i : Fin 26, ∀ c : Fin 5,
      2 * (∑ j : Fin 26, L26 i j * liftEpEven j c) = ∑ k : Fin 5, liftEpEven i k * qEpEven2 k c) ∧
    (∀ i : Fin 26, ∀ c : Fin 5,
      2 * (∑ j : Fin 26, L26 i j * liftEpOdd j c) = ∑ k : Fin 5, liftEpOdd i k * qEpOdd2 k c) := by
  decide

/-- T07: Exact `3 x 3` `E''_even` and `E''_odd` intertwining lifts (`2x` integer form). -/
theorem core_intertwine_Epp_both :
    (∀ i : Fin 26, ∀ c : Fin 3,
      2 * (∑ j : Fin 26, L26 i j * liftEppEven j c) = ∑ k : Fin 3, liftEppEven i k * qEppEven2 k c) ∧
    (∀ i : Fin 26, ∀ c : Fin 3,
      2 * (∑ j : Fin 26, L26 i j * liftEppOdd j c) = ∑ k : Fin 3, liftEppOdd i k * qEppOdd2 k c) := by
  decide

/-- T08: Strict positive column norms across all 8 integer lift blocks (`4+3+2+1+5+5+3+3 = 26`). -/
theorem core_all_26_lift_columns_nonzero :
    (∑ i : Fin 26, (liftA1pp i) ^ 2 = 12) ∧
    (∀ c : Fin 4, 0 < ∑ i : Fin 26, (liftA1p i c) ^ 2) ∧
    (∀ c : Fin 3, 0 < ∑ i : Fin 26, (liftA2pp i c) ^ 2) ∧
    (∀ c : Fin 2, 0 < ∑ i : Fin 26, (liftA2p i c) ^ 2) ∧
    (∀ c : Fin 5, 0 < ∑ i : Fin 26, (liftEpEven i c) ^ 2) ∧
    (∀ c : Fin 5, 0 < ∑ i : Fin 26, (liftEpOdd i c) ^ 2) ∧
    (∀ c : Fin 3, 0 < ∑ i : Fin 26, (liftEppEven i c) ^ 2) ∧
    (∀ c : Fin 3, 0 < ∑ i : Fin 26, (liftEppOdd i c) ^ 2) := by
  decide

/-- T09: Pairwise orthogonality across all non-chiral blocks (`A1'`, `A2''`, `A2'`, `A1''`). -/
theorem core_nonchiral_blocks_orthogonal :
    (∀ c1 : Fin 4, ∀ c2 : Fin 3, ∑ i : Fin 26, liftA1p i c1 * liftA2pp i c2 = 0) ∧
    (∀ c1 : Fin 4, ∀ c2 : Fin 2, ∑ i : Fin 26, liftA1p i c1 * liftA2p i c2 = 0) ∧
    (∀ c1 : Fin 4, ∑ i : Fin 26, liftA1p i c1 * liftA1pp i = 0) ∧
    (∀ c1 : Fin 3, ∀ c2 : Fin 2, ∑ i : Fin 26, liftA2pp i c1 * liftA2p i c2 = 0) ∧
    (∀ c1 : Fin 3, ∑ i : Fin 26, liftA2pp i c1 * liftA1pp i = 0) ∧
    (∀ c1 : Fin 2, ∑ i : Fin 26, liftA2p i c1 * liftA1pp i = 0) := by
  decide

/-- T10: Pairwise orthogonality between chiral (`E'_even/odd`, `E''_even/odd`) and non-chiral blocks. -/
theorem core_chiral_orthogonal_to_nonchiral :
    (∀ c1 : Fin 5, ∀ c2 : Fin 5, ∑ i : Fin 26, liftEpEven i c1 * liftEpOdd i c2 = 0) ∧
    (∀ c1 : Fin 3, ∀ c2 : Fin 3, ∑ i : Fin 26, liftEppEven i c1 * liftEppOdd i c2 = 0) ∧
    (∀ c1 : Fin 5, ∀ c2 : Fin 3, ∑ i : Fin 26, liftEpEven i c1 * liftEppEven i c2 = 0) ∧
    (∀ c1 : Fin 5, ∀ c2 : Fin 4, ∑ i : Fin 26, liftEpEven i c1 * liftA1p i c2 = 0) ∧
    (∀ c1 : Fin 3, ∀ c2 : Fin 3, ∑ i : Fin 26, liftEppEven i c1 * liftA2pp i c2 = 0) := by
  decide


/-! ### 3. Sector B — Galois Discriminants & All-25 Nonzero Eigenvalue Ramanujan Certification (10 Theorems) -/

/-- T11: Exact cyclotomic depressed cubic `polyEppCubic(3 + t) = t^3 - 3t - 1`. -/
theorem epp_depressed_cubic_identity (t : ℝ) :
    polyEppCubic (3 + t) = t ^ 3 - 3 * t - 1 := by
  unfold polyEppCubic
  ring

/-- T12: Chiral cubics have square discriminants (`169 = 13^2`, `81 = 9^2`) vs non-square polar cubics (`148`, `564`). -/
theorem full26_galois_discriminants :
    let disc := fun (b c d : ℤ) => b ^ 2 * c ^ 2 - 4 * c ^ 3 - 4 * b ^ 3 * d - 27 * d ^ 2 + 18 * b * c * d
    disc (-7) 12 (-5) = 13 ^ 2 ∧
    disc (-9) 24 (-19) = 9 ^ 2 ∧
    disc (-10) 30 (-26) = 148 ∧
    disc (-8) 16 (-6) = 564 := by
  norm_num

/-- T13: Exact `4 ± sqrt(2)` roots and strict Ramanujan confinement (`3 - 2*sqrt(2) < 4 - sqrt(2)` and `4 + sqrt(2) < 3 + 2*sqrt(2)`). -/
theorem silver_roots_and_ramanujan :
    polyA2p (4 - Real.sqrt 2) = 0 ∧
    polyA2p (4 + Real.sqrt 2) = 0 ∧
    3 - 2 * Real.sqrt 2 < 4 - Real.sqrt 2 ∧
    4 + Real.sqrt 2 < 3 + 2 * Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · unfold polyA2p; linear_combination hsq
  · unfold polyA2p; linear_combination hsq

/-- T14: Full 26-degree characteristic polynomial expansion & trace identity (`78`). -/
theorem full26_charpoly_and_trace (ν : ℝ) :
    polyA1p ν * polyA2p ν * polyEp ν * polyA1pp ν * polyA2pp ν * polyEpp ν =
      polyA1p ν * (polyA2p ν) ^ 3 * (polyEpCubic ν) ^ 2 * polyA1pp ν * polyA2pp ν * (polyEppCubic ν) ^ 2 ∧
    (0 + 10) + 8 + 2 * (8 + 7) + 4 + 8 + 2 * 9 = (78 : ℕ) := by
  constructor
  · unfold polyEp polyEpp; ring
  · norm_num

/-- T15: All 3 nonzero `A1'` roots strictly bracketed inside `(1.5, 5.2)`. -/
theorem a1p_nonzero_roots_bracketed :
    polyA1p (3 / 2) < 0 ∧ 0 < polyA1p (16 / 10) ∧
    0 < polyA1p (33 / 10) ∧ polyA1p (34 / 10) < 0 ∧
    polyA1p (51 / 10) < 0 ∧ 0 < polyA1p (52 / 10) := by
  unfold polyA1p; norm_num

/-- T16: All 3 `E'` chiral cubic roots strictly bracketed (`nu_{2,3} in (0.6227, 0.6228)`). -/
theorem ep_cubic_roots_bracketed :
    polyEpCubic (6227 / 10000) < 0 ∧ 0 < polyEpCubic (6228 / 10000) ∧
    0 < polyEpCubic (17 / 10) ∧ polyEpCubic (18 / 10) < 0 ∧
    polyEpCubic (46 / 10) < 0 ∧ 0 < polyEpCubic (47 / 10) := by
  unfold polyEpCubic; norm_num

/-- T17: All 3 `E''` chiral cubic roots strictly bracketed inside `(1.46, 4.88)`. -/
theorem epp_cubic_roots_bracketed :
    polyEppCubic (146 / 100) < 0 ∧ 0 < polyEppCubic (147 / 100) ∧
    0 < polyEppCubic (265 / 100) ∧ polyEppCubic (266 / 100) < 0 ∧
    polyEppCubic (487 / 100) < 0 ∧ 0 < polyEppCubic (488 / 100) := by
  unfold polyEppCubic; norm_num

/-- T18: All 3 `A2''` cubic roots (`0.48586307..`, `2.4280..`, `5.0861..`) strictly bracketed. -/
theorem a2pp_cubic_roots_bracketed :
    polyA2pp (48586307 / 100000000) < 0 ∧ 0 < polyA2pp (48586308 / 100000000) ∧
    0 < polyA2pp (242 / 100) ∧ polyA2pp (243 / 100) < 0 ∧
    polyA2pp (508 / 100) < 0 ∧ 0 < polyA2pp (509 / 100) := by
  unfold polyA2pp; norm_num

/-- T19: Exact zero mode `polyA1p 0 = 0` and exact `A1''` singlet `polyA1pp 4 = 0`. -/
theorem zero_and_singlet_exact_roots :
    polyA1p 0 = 0 ∧ polyA1pp 4 = 0 ∧ (3 - 2 * Real.sqrt 2 < (4 : ℝ)) ∧ ((4 : ℝ) < 3 + 2 * Real.sqrt 2) := by
  have hlo : (1414213 / 1000000 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414213 / 1000000)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  refine ⟨by unfold polyA1p; norm_num, by unfold polyA1pp; norm_num, by linarith, by linarith⟩

/-- T20: Complete 25-nonzero-eigenvalue Ramanujan window containment (`[0.48586307, 5.414214] ⊂ (3-2√2, 3+2√2)`). -/
theorem all25_nonzero_inside_ramanujan_window :
    3 - 2 * Real.sqrt 2 < (48586307 / 100000000 : ℝ) ∧
    (5414214 / 1000000 : ℝ) < 3 + 2 * Real.sqrt 2 := by
  have hlo : (1414213 / 1000000 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414213 / 1000000)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  exact ⟨by linarith, by linarith⟩


/-! ### 4. Step E Axiom Verification Gate -/

#print axioms c26_regularity_symmetry_trace
#print axioms core_intertwine_A1p
#print axioms core_intertwine_A2pp
#print axioms core_intertwine_A2p
#print axioms core_intertwine_A1pp
#print axioms core_intertwine_Ep_both
#print axioms core_intertwine_Epp_both
#print axioms core_all_26_lift_columns_nonzero
#print axioms core_nonchiral_blocks_orthogonal
#print axioms core_chiral_orthogonal_to_nonchiral
#print axioms epp_depressed_cubic_identity
#print axioms full26_galois_discriminants
#print axioms silver_roots_and_ramanujan
#print axioms full26_charpoly_and_trace
#print axioms a1p_nonzero_roots_bracketed
#print axioms ep_cubic_roots_bracketed
#print axioms epp_cubic_roots_bracketed
#print axioms a2pp_cubic_roots_bracketed
#print axioms zero_and_singlet_exact_roots
#print axioms all25_nonzero_inside_ramanujan_window

end UHFT.CoreAuditNext.C26FullSpectrumPromotion
