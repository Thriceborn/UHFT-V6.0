import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace UHFT.CoreAudit

/-- Exact undirected edge list of the 26-node C₂₆(D₃ₕ) fullerene graph (39 edges).
    Orbits π = {2, 6, 12, 6}:
    - 0, 1: North & South polar anchors
    - 2..4, 5..7: North & South polar caps
    - 8..13, 14..19: North & South mid-latitude rings
    - 20..25: Equatorial ring -/
def c26Edge (u v : Nat) : Bool :=
  -- Polar anchors to polar caps (6 edges)
  (u == 0 && (v == 2 || v == 3 || v == 4)) ||
  (u == 1 && (v == 5 || v == 6 || v == 7)) ||
  -- Polar caps to mid-latitude rings (12 edges)
  (u == 2 && (v == 8 || v == 9)) ||
  (u == 3 && (v == 10 || v == 11)) ||
  (u == 4 && (v == 12 || v == 13)) ||
  (u == 5 && (v == 14 || v == 15)) ||
  (u == 6 && (v == 16 || v == 17)) ||
  (u == 7 && (v == 18 || v == 19)) ||
  -- Mid-latitude alternating internal bonds (6 edges)
  (u == 9 && v == 10) || (u == 11 && v == 12) || (u == 8 && v == 13) ||
  (u == 15 && v == 16) || (u == 17 && v == 18) || (u == 14 && v == 19) ||
  -- Mid-latitude rings to equatorial ring (12 vertical rungs)
  (u == 8 && v == 20) || (u == 9 && v == 21) || (u == 10 && v == 22) ||
  (u == 11 && v == 23) || (u == 12 && v == 24) || (u == 13 && v == 25) ||
  (u == 14 && v == 20) || (u == 15 && v == 21) || (u == 16 && v == 22) ||
  (u == 17 && v == 23) || (u == 18 && v == 24) || (u == 19 && v == 25) ||
  -- Equatorial alternating horizontal bonds forming 3 hexagons (3 edges)
  (u == 20 && v == 21) || (u == 22 && v == 23) || (u == 24 && v == 25)

def c26Adj (u v : Fin 26) : Bool :=
  c26Edge u.val v.val || c26Edge v.val u.val

lemma c26Adj_symm (u v : Fin 26) : c26Adj u v = c26Adj v u := by
  unfold c26Adj
  exact Bool.or_comm _ _

lemma c26Adj_irrefl (u : Fin 26) : c26Adj u u = false := by
  fin_cases u <;> decide

/-- Native Mathlib4 SimpleGraph realization of C₂₆(D₃ₕ). -/
def c26Graph : SimpleGraph (Fin 26) where
  Adj u v := c26Adj u v = true
  symm u v h := by rw [c26Adj_symm]; exact h
  loopless u h := by rw [c26Adj_irrefl] at h; exact Bool.false_ne_true h

instance : DecidableRel c26Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (c26Adj u v = true))

/-- Every vertex of C₂₆(D₃ₕ) has degree exactly 3 (strict 3-regularity). -/
theorem c26_three_regular :
    ∀ v : Fin 26, (Finset.univ.filter (fun u : Fin 26 => c26Adj v u = true)).card = 3 := by
  intro v
  fin_cases v <;> decide

/-- Handshaking sum 2E = 78, certifying exactly E = 39 edges in C₂₆(D₃ₕ). -/
theorem c26_handshaking_sum :
    (∑ v : Fin 26, (Finset.univ.filter (fun u : Fin 26 => c26Adj v u = true)).card) = 78 := by
  simp [c26_three_regular]

/-- Exact 26×26 combinatorial graph Laplacian L₂₆ = 3I − A over ℝ. -/
def L26 : Matrix (Fin 26) (Fin 26) ℝ :=
  fun i j => if i = j then 3 else if c26Adj i j then -1 else 0

theorem L26_symmetric : L26.transpose = L26 := by
  ext i j
  simp only [Matrix.transpose_apply, L26]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h', c26Adj_symm]

theorem L26_trace : Matrix.trace L26 = 78 := by
  simp [Matrix.trace, Matrix.diag, L26]

/-- Exact 3×3 A₂'' quotient matrix of L₂₆ on mirror-odd axial orbits (poles, caps, mid-lat). -/
def Q_A2pp : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => -3 | 0, 2 => 0
  | 1, 0 => -1 | 1, 1 => 3 | 1, 2 => -2
  | 2, 0 => 0 | 2, 1 => -1 | 2, 2 => 2
  | _, _ => 0

/-- A₂'' antisymmetric orbit lift from ℝ³ into ℝ²⁶ (strictly zero on equatorial nodes 20..25). -/
def a2ppLift (x : Fin 3 → ℝ) (v : Fin 26) : ℝ :=
  if v.val = 0 then x 0
  else if v.val = 1 then -x 0
  else if v.val ≤ 4 then x 1
  else if v.val ≤ 7 then -x 1
  else if v.val ≤ 13 then x 2
  else if v.val ≤ 19 then -x 2
  else 0

/-- Exact 26D-to-3D intertwining theorem: L₂₆ (a2ppLift x) = a2ppLift (Q_A2pp x). -/
theorem L26_a2pp_intertwining (x : Fin 3 → ℝ) :
    L26.mulVec (a2ppLift x) = a2ppLift (Q_A2pp.mulVec x) := by
  ext i
  fin_cases i <;>
  · simp [Matrix.mulVec, dotProduct, L26, a2ppLift, Q_A2pp, c26Adj, c26Edge,
          Fin.sum_univ_succ]
    ring

def a2ppCubic (ν : ℝ) : ℝ := ν ^ 3 - 8 * ν ^ 2 + 16 * ν - 6

/-- Exact characteristic determinant of the 3×3 A₂'' quotient matrix Q_A2pp. -/
theorem Q_A2pp_char_det (ν : ℝ) :
    Matrix.det (ν • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Q_A2pp) = a2ppCubic ν := by
  rw [Matrix.det_fin_three]
  simp [Q_A2pp, a2ppCubic]
  ring

lemma a2ppCubic_neg_at_lo : a2ppCubic (48586307 / 100000000 : ℝ) < 0 := by
  unfold a2ppCubic
  norm_num

lemma a2ppCubic_pos_at_hi : 0 < a2ppCubic (48586308 / 100000000 : ℝ) := by
  unfold a2ppCubic
  norm_num

/-- Existence of the exact fundamental spectral gap ν₁ ∈ (0.48586307, 0.48586308) via IVT. -/
theorem exists_nu1_exact_bracket :
    ∃ ν₁ : ℝ, (48586307 / 100000000 : ℝ) < ν₁ ∧ ν₁ < (48586308 / 100000000 : ℝ) ∧
      a2ppCubic ν₁ = 0 := by
  let a : ℝ := 48586307 / 100000000
  let b : ℝ := 48586308 / 100000000
  have hab : a ≤ b := by norm_num [a, b]
  have hcont : ContinuousOn a2ppCubic (Set.Icc a b) := by
    unfold a2ppCubic
    fun_prop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (a2ppCubic a) (a2ppCubic b) :=
    ⟨le_of_lt a2ppCubic_neg_at_lo, le_of_lt a2ppCubic_pos_at_hi⟩
  obtain ⟨ν₁, ⟨ha_le, hb_le⟩, hroot⟩ := intermediate_value_Icc hab hcont h0_mem
  have ha_lt : a < ν₁ := by
    rcases eq_or_lt_of_le ha_le with rfl | hlt
    · linarith [a2ppCubic_neg_at_lo]
    · exact hlt
  have hb_lt : ν₁ < b := by
    rcases eq_or_lt_of_le hb_le with rfl | hlt
    · linarith [a2ppCubic_pos_at_hi]
    · exact hlt
  exact ⟨ν₁, ha_lt, hb_lt, hroot⟩

/-- Strict monotonicity of a2ppCubic on [0, 1], certifying uniqueness of ν₁ in [0, 1]. -/
theorem a2ppCubic_strictMono_on_unit {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hxy : x < y) :
    a2ppCubic x < a2ppCubic y := by
  unfold a2ppCubic
  have hdiff :
      (y ^ 3 - 8 * y ^ 2 + 16 * y - 6) - (x ^ 3 - 8 * x ^ 2 + 16 * x - 6) =
      (y - x) * (x ^ 2 + x * y + y ^ 2 + 8 * (1 - x) + 8 * (1 - y)) := by
    ring
  have hpos1 : 0 < y - x := sub_pos.mpr hxy
  have hpos2 : 0 < x ^ 2 + x * y + y ^ 2 + 8 * (1 - x) + 8 * (1 - y) := by
    nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx0 hy0]
  nlinarith

/-- Any ν₁ in the bracket (0.48586307, 0.48586308) sits strictly inside the 3-regular
    Ramanujan passband (3 − 2√2, 3 + 2√2). -/
theorem nu1_inside_ramanujan_window {ν₁ : ℝ}
    (hlo : (48586307 / 100000000 : ℝ) < ν₁) (hhi : ν₁ < (48586308 / 100000000 : ℝ)) :
    3 - 2 * Real.sqrt 2 < ν₁ ∧ ν₁ < 3 + 2 * Real.sqrt 2 := by
  have hsqrt_gt : (141 / 100 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_pos : 0 < Real.sqrt 2 := by linarith
  constructor <;> linarith

/-- Exact 5-node D₃ₕ triangular bipyramid Laplacian L₅ (poles 0,1; equator 2,3,4). -/
def L5 : Matrix (Fin 5) (Fin 5) ℝ := fun i j =>
  if i = j then (if i.val < 2 then 3 else 4)
  else if (i.val < 2 ∧ j.val < 2) then 0
  else -1

theorem L5_polar_dipole_eigenpair :
    L5.mulVec ![1, -1, 0, 0, 0] = (3 : ℝ) • ![1, -1, 0, 0, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, L5, Fin.sum_univ_succ] <;> ring

theorem L5_radial_breathing_eigenpair :
    L5.mulVec ![3, 3, -2, -2, -2] = (5 : ℝ) • ![3, 3, -2, -2, -2] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, L5, Fin.sum_univ_succ] <;> ring

#print axioms c26_three_regular
#print axioms L26_a2pp_intertwining
#print axioms Q_A2pp_char_det
#print axioms exists_nu1_exact_bracket
#print axioms nu1_inside_ramanujan_window

end UHFT.CoreAudit
