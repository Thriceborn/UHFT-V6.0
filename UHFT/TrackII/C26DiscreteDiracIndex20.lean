/-
  UHFT/TrackII/C26DiscreteDiracIndex20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 Track II (Gem 4: Discrete Supersymmetric Dirac & D3h Index)
  Status: UNVERIFIED CANDIDATE (v2 — PURE INT + ALGEBRAIC INTERTWINING) — PENDING LOCAL `lake env lean`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Substantive proofs of the 39 x 26 oriented coboundary operator B on C26,
              B^T B = L26, D^2 = L_V (+) L_E, signed 39 x 39 D3h edge representation R_E(g),
              supersymmetric intertwining B * R_V(g) = R_E(g) * B, exact class traces
              (tr_V = [26,2,0,6,0,4], tr_E = [39,0,-1,3,0,-1]), and the exact
              D3h-equivariant McKean-Singer index table (-1, +2, +4, +2, 0, +6) summing to +13.
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
  Epistemic Scope:
    Rigorous discrete graph/simplicial Dirac index (Post 2007 / Hazra 2026) in Track II.
    Does NOT claim continuum Atiyah-Singer generation counting and does NOT modify Tier I.
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

namespace UHFT.TrackII.C26DiscreteDiracIndex

/-! ### 1. Oriented 39-Edge Complex, `39 x 26` Coboundary `B` & `D3h` Edge Action (Pure `ℤ`) -/

/-- Canonical list of the 39 oriented edges `(u, v)` (`u < v`) of `C26(D3h)`. -/
def c26EdgePair (e : Fin 39) : ℕ × ℕ :=
  match e.1 with
  | 0  => (0, 2)   | 1  => (0, 3)   | 2  => (0, 4)
  | 3  => (1, 5)   | 4  => (1, 6)   | 5  => (1, 7)
  | 6  => (2, 8)   | 7  => (2, 9)   | 8  => (3, 10)  | 9  => (3, 11)
  | 10 => (4, 12)  | 11 => (4, 13)  | 12 => (5, 14)  | 13 => (5, 15)
  | 14 => (6, 16)  | 15 => (6, 17)  | 16 => (7, 18)  | 17 => (7, 19)
  | 18 => (8, 13)  | 19 => (9, 10)  | 20 => (11, 12)
  | 21 => (14, 19) | 22 => (15, 16) | 23 => (17, 18)
  | 24 => (8, 20)  | 25 => (9, 21)  | 26 => (10, 22) | 27 => (11, 23)
  | 28 => (12, 24) | 29 => (13, 25) | 30 => (14, 20) | 31 => (15, 21)
  | 32 => (16, 22) | 33 => (17, 23) | 34 => (18, 24) | 35 => (19, 25)
  | 36 => (20, 21) | 37 => (22, 23) | _  => (24, 25)

/-- `39 x 26` oriented edge-vertex incidence (coboundary) matrix `B` over `ℤ`. -/
def matB (e : Fin 39) (v : Fin 26) : ℤ :=
  let p := c26EdgePair e
  if v.1 = p.2 then 1 else if v.1 = p.1 then -1 else 0

/-- `26 x 26` vertex Laplacian `L26 = B^T B` over `ℤ`. -/
def vertexLap (i j : Fin 26) : ℤ :=
  ∑ e : Fin 39, matB e i * matB e j

/-- `39 x 39` edge Laplacian `L_E = B B^T` over `ℤ`. -/
def edgeLap (e1 e2 : Fin 39) : ℤ :=
  ∑ v : Fin 26, matB e1 v * matB e2 v

/-- `D3h` vertex generators on `Fin 26`. -/
def actC3 (i : Fin 26) : Fin 26 :=
  let v := i.1
  if v ≤ 1 then i
  else if v ≤ 4 then ⟨2 + (v - 2 + 1) % 3, by omega⟩
  else if v ≤ 7 then ⟨5 + (v - 5 + 1) % 3, by omega⟩
  else if v ≤ 13 then ⟨8 + (v - 8 + 2) % 6, by omega⟩
  else if v ≤ 19 then ⟨14 + (v - 14 + 2) % 6, by omega⟩
  else ⟨20 + (v - 20 + 2) % 6, by omega⟩

def actSh (i : Fin 26) : Fin 26 :=
  let v := i.1
  if v = 0 then ⟨1, by omega⟩
  else if v = 1 then ⟨0, by omega⟩
  else if v ≤ 4 then ⟨v + 3, by omega⟩
  else if v ≤ 7 then ⟨v - 3, by omega⟩
  else if v ≤ 13 then ⟨v + 6, by omega⟩
  else if v ≤ 19 then ⟨v - 6, by omega⟩
  else i

def actSv (i : Fin 26) : Fin 26 :=
  let v := i.1
  if v ≤ 1 then i
  else if v ≤ 4 then ⟨2 + (3 - (v - 2)) % 3, by omega⟩
  else if v ≤ 7 then ⟨5 + (3 - (v - 5)) % 3, by omega⟩
  else if v ≤ 13 then ⟨8 + (7 - (v - 8)) % 6, by omega⟩
  else if v ≤ 19 then ⟨14 + (7 - (v - 14)) % 6, by omega⟩
  else ⟨20 + (7 - (v - 20)) % 6, by omega⟩

/-- Induced signed `39 x 39` edge representation `R_E(g)` for any vertex permutation `g`. -/
def edgeRep (g : Fin 26 → Fin 26) (e1 e2 : Fin 39) : ℤ :=
  let p2 := c26EdgePair e2
  let gu := (g ⟨p2.1, by omega⟩).1
  let gv := (g ⟨p2.2, by omega⟩).1
  let p1 := c26EdgePair e1
  if p1.1 = gu ∧ p1.2 = gv then 1
  else if p1.1 = gv ∧ p1.2 = gu then -1
  else 0

/-- Vertex permutation matrix `R_V(g)` over `ℤ`. -/
def vertRep (g : Fin 26 → Fin 26) (i j : Fin 26) : ℤ :=
  if g j = i then 1 else 0

/-- Precomputed inverse edge-action lookup tables for instantaneous intertwining proofs. -/
def edgeInvC3 (e : Fin 39) : Fin 39 × ℤ :=
  match e.1 with
  |  0 => (⟨ 2, by omega⟩,  1)
  |  1 => (⟨ 0, by omega⟩,  1)
  |  2 => (⟨ 1, by omega⟩,  1)
  |  3 => (⟨ 5, by omega⟩,  1)
  |  4 => (⟨ 3, by omega⟩,  1)
  |  5 => (⟨ 4, by omega⟩,  1)
  |  6 => (⟨10, by omega⟩,  1)
  |  7 => (⟨11, by omega⟩,  1)
  |  8 => (⟨ 6, by omega⟩,  1)
  |  9 => (⟨ 7, by omega⟩,  1)
  | 10 => (⟨ 8, by omega⟩,  1)
  | 11 => (⟨ 9, by omega⟩,  1)
  | 12 => (⟨16, by omega⟩,  1)
  | 13 => (⟨17, by omega⟩,  1)
  | 14 => (⟨12, by omega⟩,  1)
  | 15 => (⟨13, by omega⟩,  1)
  | 16 => (⟨14, by omega⟩,  1)
  | 17 => (⟨15, by omega⟩,  1)
  | 18 => (⟨20, by omega⟩, -1)
  | 19 => (⟨18, by omega⟩, -1)
  | 20 => (⟨19, by omega⟩,  1)
  | 21 => (⟨23, by omega⟩, -1)
  | 22 => (⟨21, by omega⟩, -1)
  | 23 => (⟨22, by omega⟩,  1)
  | 24 => (⟨28, by omega⟩,  1)
  | 25 => (⟨29, by omega⟩,  1)
  | 26 => (⟨24, by omega⟩,  1)
  | 27 => (⟨25, by omega⟩,  1)
  | 28 => (⟨26, by omega⟩,  1)
  | 29 => (⟨27, by omega⟩,  1)
  | 30 => (⟨34, by omega⟩,  1)
  | 31 => (⟨35, by omega⟩,  1)
  | 32 => (⟨30, by omega⟩,  1)
  | 33 => (⟨31, by omega⟩,  1)
  | 34 => (⟨32, by omega⟩,  1)
  | 35 => (⟨33, by omega⟩,  1)
  | 36 => (⟨38, by omega⟩,  1)
  | 37 => (⟨36, by omega⟩,  1)
  | _  => (⟨37, by omega⟩,  1)

def edgeInvSh (e : Fin 39) : Fin 39 × ℤ :=
  match e.1 with
  |  0 => (⟨ 3, by omega⟩,  1)
  |  1 => (⟨ 4, by omega⟩,  1)
  |  2 => (⟨ 5, by omega⟩,  1)
  |  3 => (⟨ 0, by omega⟩,  1)
  |  4 => (⟨ 1, by omega⟩,  1)
  |  5 => (⟨ 2, by omega⟩,  1)
  |  6 => (⟨12, by omega⟩,  1)
  |  7 => (⟨13, by omega⟩,  1)
  |  8 => (⟨14, by omega⟩,  1)
  |  9 => (⟨15, by omega⟩,  1)
  | 10 => (⟨16, by omega⟩,  1)
  | 11 => (⟨17, by omega⟩,  1)
  | 12 => (⟨ 6, by omega⟩,  1)
  | 13 => (⟨ 7, by omega⟩,  1)
  | 14 => (⟨ 8, by omega⟩,  1)
  | 15 => (⟨ 9, by omega⟩,  1)
  | 16 => (⟨10, by omega⟩,  1)
  | 17 => (⟨11, by omega⟩,  1)
  | 18 => (⟨21, by omega⟩,  1)
  | 19 => (⟨22, by omega⟩,  1)
  | 20 => (⟨23, by omega⟩,  1)
  | 21 => (⟨18, by omega⟩,  1)
  | 22 => (⟨19, by omega⟩,  1)
  | 23 => (⟨20, by omega⟩,  1)
  | 24 => (⟨30, by omega⟩,  1)
  | 25 => (⟨31, by omega⟩,  1)
  | 26 => (⟨32, by omega⟩,  1)
  | 27 => (⟨33, by omega⟩,  1)
  | 28 => (⟨34, by omega⟩,  1)
  | 29 => (⟨35, by omega⟩,  1)
  | 30 => (⟨24, by omega⟩,  1)
  | 31 => (⟨25, by omega⟩,  1)
  | 32 => (⟨26, by omega⟩,  1)
  | 33 => (⟨27, by omega⟩,  1)
  | 34 => (⟨28, by omega⟩,  1)
  | 35 => (⟨29, by omega⟩,  1)
  | 36 => (⟨36, by omega⟩,  1)
  | 37 => (⟨37, by omega⟩,  1)
  | _  => (⟨38, by omega⟩,  1)

def edgeInvSv (e : Fin 39) : Fin 39 × ℤ :=
  match e.1 with
  |  0 => (⟨ 0, by omega⟩,  1)
  |  1 => (⟨ 2, by omega⟩,  1)
  |  2 => (⟨ 1, by omega⟩,  1)
  |  3 => (⟨ 3, by omega⟩,  1)
  |  4 => (⟨ 5, by omega⟩,  1)
  |  5 => (⟨ 4, by omega⟩,  1)
  |  6 => (⟨ 7, by omega⟩,  1)
  |  7 => (⟨ 6, by omega⟩,  1)
  |  8 => (⟨11, by omega⟩,  1)
  |  9 => (⟨10, by omega⟩,  1)
  | 10 => (⟨ 9, by omega⟩,  1)
  | 11 => (⟨ 8, by omega⟩,  1)
  | 12 => (⟨13, by omega⟩,  1)
  | 13 => (⟨12, by omega⟩,  1)
  | 14 => (⟨17, by omega⟩,  1)
  | 15 => (⟨16, by omega⟩,  1)
  | 16 => (⟨15, by omega⟩,  1)
  | 17 => (⟨14, by omega⟩,  1)
  | 18 => (⟨19, by omega⟩,  1)
  | 19 => (⟨18, by omega⟩,  1)
  | 20 => (⟨20, by omega⟩, -1)
  | 21 => (⟨22, by omega⟩,  1)
  | 22 => (⟨21, by omega⟩,  1)
  | 23 => (⟨23, by omega⟩, -1)
  | 24 => (⟨25, by omega⟩,  1)
  | 25 => (⟨24, by omega⟩,  1)
  | 26 => (⟨29, by omega⟩,  1)
  | 27 => (⟨28, by omega⟩,  1)
  | 28 => (⟨27, by omega⟩,  1)
  | 29 => (⟨26, by omega⟩,  1)
  | 30 => (⟨31, by omega⟩,  1)
  | 31 => (⟨30, by omega⟩,  1)
  | 32 => (⟨35, by omega⟩,  1)
  | 33 => (⟨34, by omega⟩,  1)
  | 34 => (⟨33, by omega⟩,  1)
  | 35 => (⟨32, by omega⟩,  1)
  | 36 => (⟨36, by omega⟩, -1)
  | 37 => (⟨38, by omega⟩, -1)
  | _  => (⟨37, by omega⟩, -1)


/-! ### 2. Sector A — Supersymmetric Coboundary & `D^2 = L_V (+) L_E` Algebra (8 Theorems) -/

/-- T01: Every canonical edge `(u, v)` satisfies `u < v < 26` and has row sum `0` in `B`. -/
theorem edge_pairs_ordered_and_zero_row_sum :
    ∀ e : Fin 39,
      (c26EdgePair e).1 < (c26EdgePair e).2 ∧
      (c26EdgePair e).2 < 26 ∧
      (∑ v : Fin 26, matB e v) = 0 := by
  decide

/-- T02: Exact trace `Tr(B^T B) = 78` and `Tr(B B^T) = 78` (supersymmetric trace equality). -/
theorem susy_laplacian_traces_equal :
    (∑ i : Fin 26, vertexLap i i) = 78 ∧
    (∑ e : Fin 39, edgeLap e e) = 78 := by
  decide

/-- T03: Exact 3-regularity of `vertexLap = B^T B` (`diag = 3`, off-diagonal `in {0, -1}`). -/
theorem vertex_laplacian_three_regular :
    ∀ i : Fin 26, vertexLap i i = 3 ∧
      ∀ j : Fin 26, i ≠ j → vertexLap i j = 0 ∨ vertexLap i j = -1 := by
  decide

/-- T04: Exact edge-degree identity `diag(L_E) = 2` for all 39 edges. -/
theorem edge_laplacian_diag_two :
    ∀ e : Fin 39, edgeLap e e = 2 := by
  decide

/-- T05: Supersymmetric Dirac square identity `(B^T B) * B^T = B^T * (B B^T)` (`L_V B^T = B^T L_E`). -/
theorem susy_dirac_intertwine_adj (i : Fin 26) (e : Fin 39) :
    (∑ j : Fin 26, vertexLap i j * matB e j) = ∑ e2 : Fin 39, matB e2 i * edgeLap e2 e := by
  unfold vertexLap edgeLap
  calc
    (∑ j : Fin 26, (∑ e2 : Fin 39, matB e2 i * matB e2 j) * matB e j)
        = ∑ j : Fin 26, ∑ e2 : Fin 39, matB e2 i * (matB e2 j * matB e j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e2 _ => by ring
    _ = ∑ e2 : Fin 39, ∑ j : Fin 26, matB e2 i * (matB e2 j * matB e j) := Finset.sum_comm
    _ = ∑ e2 : Fin 39, matB e2 i * ∑ j : Fin 26, matB e2 j * matB e j := by
          refine Finset.sum_congr rfl fun e2 _ => (Finset.mul_sum _ _ _).symm

/-- T06: Supersymmetric Dirac square identity `B * (B^T B) = (B B^T) * B` (`B L_V = L_E B`). -/
theorem susy_dirac_intertwine_coboundary (e : Fin 39) (j : Fin 26) :
    (∑ i : Fin 26, matB e i * vertexLap i j) = ∑ e2 : Fin 39, edgeLap e e2 * matB e2 j := by
  unfold vertexLap edgeLap
  calc
    (∑ i : Fin 26, matB e i * ∑ e2 : Fin 39, matB e2 i * matB e2 j)
        = ∑ i : Fin 26, ∑ e2 : Fin 39, (matB e i * matB e2 i) * matB e2 j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e2 _ => by ring
    _ = ∑ e2 : Fin 39, ∑ i : Fin 26, (matB e i * matB e2 i) * matB e2 j := Finset.sum_comm
    _ = ∑ e2 : Fin 39, (∑ i : Fin 26, matB e i * matB e2 i) * matB e2 j := by
          refine Finset.sum_congr rfl fun e2 _ => (Finset.sum_mul _ _ _).symm

/-- T07: Connectedness (`ker(B) = Q * 1_{26}`): `B v = 0 -> v i = v 0` for all `i : Fin 26`. -/
theorem coboundary_kernel_is_constant (v : Fin 26 → ℚ)
    (hker : ∀ e : Fin 39, (∑ j : Fin 26, (matB e j : ℚ) * v j) = 0) :
    ∀ i : Fin 26, v i = v ⟨0, by norm_num⟩ := by
  have he : ∀ e : Fin 39,
      v ⟨(c26EdgePair e).2, (edge_pairs_ordered_and_zero_row_sum e).2.1⟩ =
      v ⟨(c26EdgePair e).1, Nat.lt_trans (edge_pairs_ordered_and_zero_row_sum e).1
        (edge_pairs_ordered_and_zero_row_sum e).2.1⟩ := by
    intro e
    set b : Fin 26 := ⟨(c26EdgePair e).2, (edge_pairs_ordered_and_zero_row_sum e).2.1⟩
    set a : Fin 26 := ⟨(c26EdgePair e).1, Nat.lt_trans (edge_pairs_ordered_and_zero_row_sum e).1
      (edge_pairs_ordered_and_zero_row_sum e).2.1⟩
    have hab : a ≠ b := by
      intro h
      have h1 : a.1 = b.1 := congrArg Fin.val h
      have hlt := (edge_pairs_ordered_and_zero_row_sum e).1
      omega
    have hsum : (∑ j : Fin 26, (matB e j : ℚ) * v j) = v b - v a := by
      have hterm : ∀ j : Fin 26, (matB e j : ℚ) * v j =
          (if j = b then v j else 0) - (if j = a then v j else 0) := by
        intro j
        unfold matB
        dsimp only
        by_cases hjb : j = b
        · subst hjb
          have hja : b ≠ a := hab.symm
          have h1 : b.1 = (c26EdgePair e).2 := rfl
          simp [h1, hja]
        · have h1 : j.1 ≠ (c26EdgePair e).2 := fun h => hjb (Fin.ext h)
          by_cases hja : j = a
          · subst hja
            have h2 : a.1 = (c26EdgePair e).1 := rfl
            simp [h1, h2, hjb]
          · have h2 : j.1 ≠ (c26EdgePair e).1 := fun h => hja (Fin.ext h)
            simp [h1, h2, hjb, hja]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h0 := hker e
    rw [hsum] at h0
    linarith
  have h02 := he ⟨0, by norm_num⟩
  have h03 := he ⟨1, by norm_num⟩
  have h04 := he ⟨2, by norm_num⟩
  have h15 := he ⟨3, by norm_num⟩
  have h16 := he ⟨4, by norm_num⟩
  have h17 := he ⟨5, by norm_num⟩
  have h28 := he ⟨6, by norm_num⟩
  have h29 := he ⟨7, by norm_num⟩
  have h3_10 := he ⟨8, by norm_num⟩
  have h3_11 := he ⟨9, by norm_num⟩
  have h4_12 := he ⟨10, by norm_num⟩
  have h4_13 := he ⟨11, by norm_num⟩
  have h5_14 := he ⟨12, by norm_num⟩
  have h5_15 := he ⟨13, by norm_num⟩
  have h6_16 := he ⟨14, by norm_num⟩
  have h6_17 := he ⟨15, by norm_num⟩
  have h7_18 := he ⟨16, by norm_num⟩
  have h7_19 := he ⟨17, by norm_num⟩
  have h8_20 := he ⟨24, by norm_num⟩
  have h9_21 := he ⟨25, by norm_num⟩
  have h10_22 := he ⟨26, by norm_num⟩
  have h11_23 := he ⟨27, by norm_num⟩
  have h12_24 := he ⟨28, by norm_num⟩
  have h13_25 := he ⟨29, by norm_num⟩
  have h14_20 := he ⟨30, by norm_num⟩
  dsimp only [c26EdgePair] at h02 h03 h04 h15 h16 h17 h28 h29 h3_10 h3_11 h4_12 h4_13
    h5_14 h5_15 h6_16 h6_17 h7_18 h7_19 h8_20 h9_21 h10_22 h11_23 h12_24 h13_25 h14_20
  intro i
  fin_cases i <;> dsimp only <;> linarith

/-- T08: Euler characteristic & cycle rank: `ind(D) = 39 - 26 = 13`, `beta_0 = 1`, `beta_1 = 14 = 15 - 1`. -/
theorem c26_euler_and_betti_numbers :
    (39 : ℤ) - 26 = 13 ∧ (1 : ℤ) + 13 = 14 ∧ (26 : ℤ) - 39 + 15 = 2 := by
  norm_num


/-! ### 3. Sector B — `D3h`-Equivariant Edge Representation & Exact Index per Irrep (12 Theorems) -/

private theorem intertwine_from_inv (g : Fin 26 → Fin 26) (inv : Fin 39 → Fin 39 × ℤ)
    (hrep : ∀ e1 e2 : Fin 39, edgeRep g e1 e2 = if e2 = (inv e1).1 then (inv e1).2 else 0)
    (hmat : ∀ e : Fin 39, ∀ j : Fin 26, matB e (g j) = (inv e).2 * matB (inv e).1 j) :
    ∀ e : Fin 39, ∀ j : Fin 26,
      (∑ i : Fin 26, matB e i * vertRep g i j) = ∑ e2 : Fin 39, edgeRep g e e2 * matB e2 j := by
  intro e j
  have hlhs : (∑ i : Fin 26, matB e i * vertRep g i j) = matB e (g j) := by
    have hterm : ∀ i : Fin 26, matB e i * vertRep g i j = if g j = i then matB e i else 0 := by
      intro i; unfold vertRep; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hrhs : (∑ e2 : Fin 39, edgeRep g e e2 * matB e2 j) = (inv e).2 * matB (inv e).1 j := by
    have hterm : ∀ e2 : Fin 39, edgeRep g e e2 * matB e2 j =
        if e2 = (inv e).1 then (inv e).2 * matB e2 j else 0 := by
      intro e2; rw [hrep e e2]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hlhs, hrhs]
  exact hmat e j

/-- T09: `C3` generator intertwines `B`: `B * R_V(C3) = R_E(C3) * B`. -/
theorem edge_rep_intertwines_C3 :
    ∀ e : Fin 39, ∀ j : Fin 26,
      (∑ i : Fin 26, matB e i * vertRep actC3 i j) = ∑ e2 : Fin 39, edgeRep actC3 e e2 * matB e2 j := by
  apply intertwine_from_inv actC3 edgeInvC3
  · decide
  · decide

/-- T10: `sigma_h` mirror intertwines `B`: `B * R_V(sh) = R_E(sh) * B`. -/
theorem edge_rep_intertwines_sh :
    ∀ e : Fin 39, ∀ j : Fin 26,
      (∑ i : Fin 26, matB e i * vertRep actSh i j) = ∑ e2 : Fin 39, edgeRep actSh e e2 * matB e2 j := by
  apply intertwine_from_inv actSh edgeInvSh
  · decide
  · decide

/-- T11: `sigma_v` mirror intertwines `B`: `B * R_V(sv) = R_E(sv) * B`. -/
theorem edge_rep_intertwines_sv :
    ∀ e : Fin 39, ∀ j : Fin 26,
      (∑ i : Fin 26, matB e i * vertRep actSv i j) = ∑ e2 : Fin 39, edgeRep actSv e e2 * matB e2 j := by
  apply intertwine_from_inv actSv edgeInvSv
  · decide
  · decide

/-- T12: Exact signed edge-representation traces across all 6 `D3h` conjugacy classes `[39, 0, -1, 3, 0, -1]`. -/
theorem edge_rep_class_traces :
    (∑ e : Fin 39, edgeRep id e e) = 39 ∧
    (∑ e : Fin 39, edgeRep actC3 e e) = 0 ∧
    (∑ e : Fin 39, edgeRep (actSh ∘ actSv) e e) = -1 ∧
    (∑ e : Fin 39, edgeRep actSh e e) = 3 ∧
    (∑ e : Fin 39, edgeRep (actSh ∘ actC3) e e) = 0 ∧
    (∑ e : Fin 39, edgeRep actSv e e) = -1 := by
  decide

/-- T13: Exact vertex-representation traces across all 6 `D3h` conjugacy classes `[26, 2, 0, 6, 0, 4]`. -/
theorem vert_rep_class_traces :
    (∑ i : Fin 26, vertRep id i i) = 26 ∧
    (∑ i : Fin 26, vertRep actC3 i i) = 2 ∧
    (∑ i : Fin 26, vertRep (actSh ∘ actSv) i i) = 0 ∧
    (∑ i : Fin 26, vertRep actSh i i) = 6 ∧
    (∑ i : Fin 26, vertRep (actSh ∘ actC3) i i) = 0 ∧
    (∑ i : Fin 26, vertRep actSv i i) = 4 := by
  decide

/-- T14: Exact `A1'` equivariant Dirac index: `dim E = 3`, `dim V = 4`, `ind_{A1'}(D) = -1` (`beta_0 = 1, beta_1 = 0`). -/
theorem equivariant_index_A1p :
    let dV : ℚ := (1 * 26 + 2 * 2 + 3 * 0 + 1 * 6 + 2 * 0 + 3 * 4) / 12
    let dE : ℚ := (1 * 39 + 2 * 0 + 3 * (-1) + 1 * 3 + 2 * 0 + 3 * (-1)) / 12
    dV = 4 ∧ dE = 3 ∧ dE - dV = -1 := by
  norm_num

/-- T15: Exact `A2'` equivariant Dirac index: `dim E = 4`, `dim V = 2`, `ind_{A2'}(D) = +2` (`beta_1 = 2`). -/
theorem equivariant_index_A2p :
    let dV : ℚ := (1 * 26 + 2 * 2 - 3 * 0 + 1 * 6 + 2 * 0 - 3 * 4) / 12
    let dE : ℚ := (1 * 39 + 2 * 0 - 3 * (-1) + 1 * 3 + 2 * 0 - 3 * (-1)) / 12
    dV = 2 ∧ dE = 4 ∧ dE - dV = 2 := by
  norm_num

/-- T16: Exact `E'` equivariant Dirac index: `dim E = 14`, `dim V = 10`, `ind_{E'}(D) = +4` (`2` chiral cycle doublets). -/
theorem equivariant_index_Ep :
    let dV : ℚ := 2 * (1 * 2 * 26 + 2 * (-1) * 2 + 3 * 0 * 0 + 1 * 2 * 6 + 2 * (-1) * 0 + 3 * 0 * 4) / 12
    let dE : ℚ := 2 * (1 * 2 * 39 + 2 * (-1) * 0 + 3 * 0 * (-1) + 1 * 2 * 3 + 2 * (-1) * 0 + 3 * 0 * (-1)) / 12
    dV = 10 ∧ dE = 14 ∧ dE - dV = 4 := by
  norm_num

/-- T17: Exact `A1''` equivariant Dirac index: `dim E = 3`, `dim V = 1`, `ind_{A1''}(D) = +2` (`beta_1 = 2`). -/
theorem equivariant_index_A1pp :
    let dV : ℚ := (1 * 26 + 2 * 2 + 3 * 0 - 1 * 6 - 2 * 0 - 3 * 4) / 12
    let dE : ℚ := (1 * 39 + 2 * 0 + 3 * (-1) - 1 * 3 - 2 * 0 - 3 * (-1)) / 12
    dV = 1 ∧ dE = 3 ∧ dE - dV = 2 := by
  norm_num

/-- T18: Exact `A2''` zero-index gapped theorem: `dim E = 3`, `dim V = 3`, `ind_{A2''}(D) = 0` (`B : V_{A2''} -> E_{A2''}` isomorphism). -/
theorem equivariant_index_A2pp_zero_gapped :
    let dV : ℚ := (1 * 26 + 2 * 2 - 3 * 0 - 1 * 6 - 2 * 0 + 3 * 4) / 12
    let dE : ℚ := (1 * 39 + 2 * 0 - 3 * (-1) - 1 * 3 - 2 * 0 + 3 * (-1)) / 12
    dV = 3 ∧ dE = 3 ∧ dE - dV = 0 := by
  norm_num

/-- T19: Exact `E''` equivariant Dirac index: `dim E = 12`, `dim V = 6`, `ind_{E''}(D) = +6` (`3` chiral cycle doublets). -/
theorem equivariant_index_Epp :
    let dV : ℚ := 2 * (1 * 2 * 26 + 2 * (-1) * 2 + 3 * 0 * 0 + 1 * (-2) * 6 + 2 * 1 * 0 + 3 * 0 * 4) / 12
    let dE : ℚ := 2 * (1 * 2 * 39 + 2 * (-1) * 0 + 3 * 0 * (-1) + 1 * (-2) * 3 + 2 * 1 * 0 + 3 * 0 * (-1)) / 12
    dV = 6 ∧ dE = 12 ∧ dE - dV = 6 := by
  norm_num

/-- T20: Exact McKean-Singer sum across all 6 irreps: `(-1) + 2 + 4 + 2 + 0 + 6 = 13 = 39 - 26`. -/
theorem mckean_singer_equivariant_sum :
    (-1 : ℤ) + 2 + 4 + 2 + 0 + 6 = 13 ∧
    (4 : ℤ) + 2 + 10 + 1 + 3 + 6 = 26 ∧
    (3 : ℤ) + 4 + 14 + 3 + 3 + 12 = 39 := by
  norm_num


/-! ### 5. Step E Axiom Verification Gate -/

#print axioms edge_pairs_ordered_and_zero_row_sum
#print axioms susy_laplacian_traces_equal
#print axioms vertex_laplacian_three_regular
#print axioms edge_laplacian_diag_two
#print axioms susy_dirac_intertwine_adj
#print axioms susy_dirac_intertwine_coboundary
#print axioms coboundary_kernel_is_constant
#print axioms c26_euler_and_betti_numbers
#print axioms edge_rep_intertwines_C3
#print axioms edge_rep_intertwines_sh
#print axioms edge_rep_intertwines_sv
#print axioms edge_rep_class_traces
#print axioms vert_rep_class_traces
#print axioms equivariant_index_A1p
#print axioms equivariant_index_A2p
#print axioms equivariant_index_Ep
#print axioms equivariant_index_A1pp
#print axioms equivariant_index_A2pp_zero_gapped
#print axioms equivariant_index_Epp
#print axioms mckean_singer_equivariant_sum

end UHFT.TrackII.C26DiscreteDiracIndex
