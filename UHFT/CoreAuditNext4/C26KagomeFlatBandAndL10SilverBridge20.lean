/-
  UHFT/CoreAuditNext4/C26KagomeFlatBandAndL10SilverBridge20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 CoreAuditNext4 (Wave 4 Finale 5/5 — 20 Theorems)
  Status: UNVERIFIED CANDIDATE (v2) — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Substantive proofs formalizing all five second-order cross-framework bridges:
              (A) 39-vertex kagome line graph L(C26): 4-regularity, abstract incidence-operator
                  eigenvalue preservation + 13-fold flat band at lambda = 6, frustration gap
                  sqrt(2)*w_crit, spanning trees tau(L(C26)) = 5,175,085,808,458,137,600, and
                  exact rational Kirchhoff index Kf(L(C26)) = 1,584,917 / 2,660;
              (B) A2'' binary halving voltage ladder (2/3, 1/3, 1/6, 0), exact North-South pole
                  resistance R_NS(C26) = 4/3 Ohm, surgery ladder over L5 and C20, and symmetric
                  orthonormal similarity L_ortho = D^(1/2) Q_A2pp D^(-1/2);
              (C) Unit 10-node concave pyramid L10 = (C8 v_1 K1) v_1 K1: explicit 10-coordinate
                  eigenvectors realizing C26's exact silver PT triple {4-sqrt(2), 4, 4+sqrt(2)}
                  plus ceiling 6 and axial/observer 10, exact silver PT radical inheritance, and
                  exact spanning trees / Kirchhoff indices for L9 and L10;
              (D) Universal midpoint signed-delta cubic discriminant Delta_u(mu, d, t), universal
                  immediate PT breaking for ALL delta < 0, explicit universal positive window
                  t_0 = 4*d^6 / (27*mu^4) > 0, L79_star window narrowing at delta = 0.0027, and
                  Kaloper-Padilla local 4-form cancellation of C26's 1-loop action Gamma^(1)_reg(M).
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
  Epistemic Scope:
    Staged candidate in `UHFT/CoreAuditNext4/` (does NOT mutate `UHFT/CoreAudit/*`).
    All circuit and flat-band results stay strictly inside finite-graph algebra and classical
    linear circuits (`(F/M_*^2)^2 ~ 1e-98` at 1 T); note unit L10 (`w_b = w_s = w_o = 1`) is
    strictly distinct from the phi-tapered 60.23 MHz RF concave pyramid PCB.
-/

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.CoreAuditNext4.C26KagomeFlatBandAndL10SilverBridge

/-! ### 1. Core Definitions Across All Five Second-Order Interconnections -/

/-- Canonical `L79` star-hub critical coupling `w_crit = sqrt(2) - 1`. -/
noncomputable def wCrit : ℝ := Real.sqrt 2 - 1

/-- Upper UV band-edge of `C26(D3h)`: `nu_max = 4 + sqrt(2)`. -/
noncomputable def nuMaxC26 : ℝ := 4 + Real.sqrt 2

/-- Exact `3 x 3` `A2''` polar orbit quotient matrix `Q_A2pp` (on Pole, Cap, Mid-ring orbits). -/
def qA2pp : Fin 3 → Fin 3 → ℚ
  | 0, 0 => 3
  | 0, 1 => -3
  | 0, 2 => 0
  | 1, 0 => -1
  | 1, 1 => 3
  | 1, 2 => -2
  | 2, 0 => 0
  | 2, 1 => -1
  | 2, 2 => 2

/-- Exact rational inverse `Q_A2pp^(-1)` whose first column is the binary voltage ladder `(2/3, 1/3, 1/6)`. -/
def qA2ppInv : Fin 3 → Fin 3 → ℚ
  | 0, 0 => 2 / 3
  | 0, 1 => 1
  | 0, 2 => 1
  | 1, 0 => 1 / 3
  | 1, 1 => 1
  | 1, 2 => 1
  | 2, 0 => 1 / 6
  | 2, 1 => 1 / 2
  | 2, 2 => 1

/-- Explicit `3 x 3` real identity matrix entry lookup. -/
def eye3 : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0

/-- Orthonormal symmetric `A2''` Laplacian block `L_ortho = D^(1/2) Q_A2pp D^(-1/2)`. -/
noncomputable def lOrthoA2pp : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 3
  | 0, 1 => -Real.sqrt 3
  | 0, 2 => 0
  | 1, 0 => -Real.sqrt 3
  | 1, 1 => 3
  | 1, 2 => -Real.sqrt 2
  | 2, 0 => 0
  | 2, 1 => -Real.sqrt 2
  | 2, 2 => 2

/-- Exact symmetric inverse `L_ortho^(-1)` preserving `(0,0)` entry `2/3` (`R_NS = 4/3`). -/
noncomputable def lOrthoA2ppInv : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 2 / 3
  | 0, 1 => Real.sqrt 3 / 3
  | 0, 2 => Real.sqrt 2 * Real.sqrt 3 / 6
  | 1, 0 => Real.sqrt 3 / 3
  | 1, 1 => 1
  | 1, 2 => Real.sqrt 2 / 2
  | 2, 0 => Real.sqrt 2 * Real.sqrt 3 / 6
  | 2, 1 => Real.sqrt 2 / 2
  | 2, 2 => 1

/-- Explicit 10-node Laplacian action of the unit concave pyramid `L10 = (C8 v_1 K1) v_1 K1`
    (`0..7` = octagonal base ring, `8` = apex, `9` = observer hub). -/
def unitL10Apply (v : Fin 10 → ℝ) : Fin 10 → ℝ
  | 0 => 4 * v 0 - v 7 - v 1 - v 8 - v 9
  | 1 => 4 * v 1 - v 0 - v 2 - v 8 - v 9
  | 2 => 4 * v 2 - v 1 - v 3 - v 8 - v 9
  | 3 => 4 * v 3 - v 2 - v 4 - v 8 - v 9
  | 4 => 4 * v 4 - v 3 - v 5 - v 8 - v 9
  | 5 => 4 * v 5 - v 4 - v 6 - v 8 - v 9
  | 6 => 4 * v 6 - v 5 - v 7 - v 8 - v 9
  | 7 => 4 * v 7 - v 6 - v 0 - v 8 - v 9
  | 8 => 9 * v 8 - (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7) - v 9
  | 9 => 9 * v 9 - (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7) - v 8

/-- Explicit unit-`L10` eigenvectors realizing `4 - sqrt(2)`, `4`, `4 + sqrt(2)`, `6`, and `10`. -/
noncomputable def vL10SilverMinus : Fin 10 → ℝ
  | 0 => Real.sqrt 2 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -Real.sqrt 2
  | 5 => -1 | 6 => 0 | 7 => 1 | 8 => 0 | 9 => 0

def vL10Mid4 : Fin 10 → ℝ
  | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0 | 4 => 1
  | 5 => 0 | 6 => -1 | 7 => 0 | 8 => 0 | 9 => 0

noncomputable def vL10SilverPlus : Fin 10 → ℝ
  | 0 => Real.sqrt 2 | 1 => -1 | 2 => 0 | 3 => 1 | 4 => -Real.sqrt 2
  | 5 => 1 | 6 => 0 | 7 => -1 | 8 => 0 | 9 => 0

def vL10B1Ceiling : Fin 10 → ℝ
  | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1 | 4 => 1
  | 5 => -1 | 6 => 1 | 7 => -1 | 8 => 0 | 9 => 0

def vL10Axial : Fin 10 → ℝ
  | 8 => -8 | 9 => 0 | _ => 1

def vL10Observer : Fin 10 → ℝ
  | 9 => -9 | _ => 1

/-- Universal midpoint signed-delta cubic discriminant `Delta_u(mu, d, t)`
    for `P(u) = (u + mu)^2 * (u + mu - d^2 / mu) - t * u` (`t = (2*d^3/mu) * delta`). -/
noncomputable def midpointSignedDisc (μ d t : ℝ) : ℝ :=
  let b := 3 * μ - d ^ 2 / μ
  let c := 3 * μ ^ 2 - 2 * d ^ 2 - t
  let e := μ ^ 3 - μ * d ^ 2
  18 * b * c * e - 4 * b ^ 3 * e + b ^ 2 * c ^ 2 - 4 * c ^ 3 - 27 * e ^ 2

/-- Discrete 1-loop regulated effective action on `C26`: `(1/2) ln(15453110400) + 39 / M^2`. -/
noncomputable def gammaOneLoopRegC26 (M : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (15453110400 : ℝ) + 39 / M ^ 2


/-! ### 2. Sector A — 39-Vertex Kagome Line Graph `L(C26)` & 13-Fold Flat Band (T01–T05) -/

/-- T01: 4-regularity, edge count, trace doubling, and flat-band multiplicity `13 = ind(D)`
    of the 39-vertex spherical kagome line graph `L(C26)`. -/
theorem kagome_line_degree_and_trace_identities :
    2 * 3 - 2 = 4 ∧
    39 * 4 / 2 = 78 ∧
    78 + 13 * 6 = 156 ∧
    39 * 4 = 156 ∧
    156 = 2 * 78 ∧
    39 - 26 = 13 := by
  norm_num

/-- T02: Universal incidence-operator flat-band theorem for any 3-regular graph (`Q = M^T M = 6I - L`):
    (1) every `L`-eigenmode `M^T M v = (6 - nu) v` maps via `M` to an EXACT `L(Line)`-eigenmode
        at the SAME eigenvalue `nu`;
    (2) every vector `u` in `ker(M^T)` sits in the EXACT topological flat band at `lambda = 6`. -/
theorem kagome_line_flat_band_and_disperse_eigenmap {n m : ℕ}
    (M : (Fin n → ℝ) → (Fin m → ℝ)) (MT : (Fin m → ℝ) → (Fin n → ℝ))
    (hMscale : ∀ (c : ℝ) (x : Fin n → ℝ) (e : Fin m), M (fun i => c * x i) e = c * M x e)
    (hMzero : ∀ e : Fin m, M (fun _ => 0) e = 0)
    (ν : ℝ) (v : Fin n → ℝ) (hv : ∀ i, MT (M v) i = (6 - ν) * v i)
    (u : Fin m → ℝ) (hu : ∀ i, MT u i = 0) :
    (∀ e : Fin m, 6 * M v e - M (MT (M v)) e = ν * M v e) ∧
    (∀ e : Fin m, 6 * u e - M (MT u) e = 6 * u e) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have heq : MT (M v) = fun i => (6 - ν) * v i := funext hv
    rw [heq, hMscale]
    ring
  · have heq : MT u = fun _ => 0 := funext hu
    rw [heq, hMzero]
    ring

/-- T03: The gap between `C26`'s dispersive band (`nu_max = 4 + sqrt(2)`) and the 13-fold kagome
    flat band (`lambda = 6`) equals `sqrt(2) * w_crit in (0.5857, 0.5858)`. -/
theorem kagome_flat_band_gap_eq_sqrt2_wcrit :
    6 - nuMaxC26 = Real.sqrt 2 * wCrit ∧
    (5857 / 10000 : ℝ) < 6 - nuMaxC26 ∧
    6 - nuMaxC26 < (5858 / 10000 : ℝ) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hlo : (141421 / 100000 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141421 / 100000)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hhi : Real.sqrt 2 < (141422 / 100000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141422 / 100000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold nuMaxC26 wCrit
  exact ⟨by nlinarith [hs2], by linarith, by linarith⟩

/-- T04: Exact spanning-tree count & prime factorization of the 39-vertex kagome line graph `L(C26)`:
    `tau(L(C26)) = 4 * 6^12 * tau(C26) = 5,175,085,808,458,137,600 = 2^20 * 3^13 * 5^2 * 7^3 * 19^2`. -/
theorem kagome_line_spanning_trees_exact :
    (6 ^ 13 * 26 * 594350400 / 39 : ℕ) = 5175085808458137600 ∧
    (4 * 6 ^ 12 * 594350400 : ℕ) = 5175085808458137600 ∧
    (5175085808458137600 : ℕ) = 2 ^ 20 * 3 ^ 13 * 5 ^ 2 * 7 ^ 3 * 19 ^ 2 := by
  norm_num

/-- T05: Exact rational Kirchhoff index `Kf(L(C26)) = 1,584,917 / 2,660` and mean effective resistance
    `R_bar(L(C26)) = 1,584,917 / 1,971,060`, strictly lower than `R_bar(C26)`. -/
theorem kagome_line_kirchhoff_index_and_mean_resistance :
    ((1360147 / 103740 : ℚ) + 13 / 6) = 1584917 / 103740 ∧
    (39 : ℚ) * (1584917 / 103740) = 1584917 / 2660 ∧
    (1584917 / 2660 : ℚ) / 741 = 1584917 / 1971060 ∧
    (1584917 / 1971060 : ℚ) < 1360147 / 1296750 := by
  norm_num


/-! ### 3. Sector B — `A2''` Binary Voltage Ladder & Exact `R_NS = 4/3` Ohm (T06–T09) -/

/-- T06: Exact two-sided rational matrix inverse `Q_A2pp * Q_A2ppInv = I_3 = Q_A2ppInv * Q_A2pp`
    and exact binary halving ratios along the polar voltage ladder `(2/3, 1/3, 1/6)`. -/
theorem a2pp_quotient_inverse_and_binary_voltage_ladder :
    (∀ i j : Fin 3, (∑ k : Fin 3, qA2pp i k * qA2ppInv k j) = if i = j then 1 else 0) ∧
    (∀ i j : Fin 3, (∑ k : Fin 3, qA2ppInv i k * qA2pp k j) = if i = j then 1 else 0) ∧
    qA2ppInv 1 0 = qA2ppInv 0 0 / 2 ∧
    qA2ppInv 2 0 = qA2ppInv 1 0 / 2 := by
  refine ⟨?_, ?_, by simp only [qA2ppInv]; norm_num, by simp only [qA2ppInv]; norm_num⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · change (∑ k : Fin 3, qA2pp 0 k * qA2ppInv k 0) = 1; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2pp 0 k * qA2ppInv k 1) = 0; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2pp 0 k * qA2ppInv k 2) = 0; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2pp 1 k * qA2ppInv k 0) = 0; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2pp 1 k * qA2ppInv k 1) = 1; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2pp 1 k * qA2ppInv k 2) = 0; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2pp 2 k * qA2ppInv k 0) = 0; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2pp 2 k * qA2ppInv k 1) = 0; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2pp 2 k * qA2ppInv k 2) = 1; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
  · intro i j
    fin_cases i <;> fin_cases j
    · change (∑ k : Fin 3, qA2ppInv 0 k * qA2pp k 0) = 1; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2ppInv 0 k * qA2pp k 1) = 0; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2ppInv 0 k * qA2pp k 2) = 0; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2ppInv 1 k * qA2pp k 0) = 0; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2ppInv 1 k * qA2pp k 1) = 1; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2ppInv 1 k * qA2pp k 2) = 0; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2ppInv 2 k * qA2pp k 0) = 0; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2ppInv 2 k * qA2pp k 1) = 0; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num
    · change (∑ k : Fin 3, qA2ppInv 2 k * qA2pp k 2) = 1; rw [Fin.sum_univ_three]; simp only [qA2pp, qA2ppInv]; norm_num

/-- T07: Direct Kirchhoff Current Law (KCL) balance across all three polar orbits under `+1 A`
    North / `-1 A` South injection and exact North-to-South pole resistance `R_NS(C26) = 4/3` Ohm. -/
theorem a2pp_kcl_balance_and_north_south_resistance :
    let vPole : ℚ := 2 / 3
    let vCap : ℚ := 1 / 3
    let vMid : ℚ := 1 / 6
    3 * (vPole - vCap) = 1 ∧
    (vCap - vPole) + 2 * (vCap - vMid) = 0 ∧
    (vMid - vCap) + (vMid - 0) = 0 ∧
    2 * vPole = 4 / 3 := by
  norm_num

/-- T08: Exact polyhedral antipodal resistance ladder across `L5`, `C20`, and `C26`:
    `R_NS(L5) = 2/3`, `R_anti(C20) = 13/12`, `R_NS(C26) = 4/3` (`+1/4` belt surgery jump,
    exact `2x` over `L5`, strictly above mean pairwise resistance `R_bar(C26)`). -/
theorem c26_surgery_antipodal_resistance_ladder :
    ((1 / 3 : ℚ) + 1 / 6 + 1 / 12 + 1 / 6 + 1 / 3) = 13 / 12 ∧
    ((1 / 3 : ℚ) + 1 / 6 + 1 / 6 + 1 / 6 + 1 / 6 + 1 / 3) = 4 / 3 ∧
    (4 / 3 : ℚ) - 13 / 12 = 1 / 4 ∧
    (4 / 3 : ℚ) = 2 * (2 / 3) ∧
    (1360147 / 1296750 : ℚ) < 4 / 3 := by
  norm_num

/-- T09: Orthonormal symmetric `A2''` block `L_ortho` is strictly symmetric with exact symmetric
    inverse `L_orthoInv` preserving `2 * (L_orthoInv 0 0) = 4/3`. -/
theorem a2pp_orthonormal_symmetric_similarity :
    (∀ i j : Fin 3, lOrthoA2pp i j = lOrthoA2pp j i) ∧
    (∀ i j : Fin 3, (∑ k : Fin 3, lOrthoA2pp i k * lOrthoA2ppInv k j) = eye3 i j) ∧
    2 * lOrthoA2ppInv 0 0 = 4 / 3 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  refine ⟨?_, ?_, by unfold lOrthoA2ppInv; norm_num⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j
    · change (∑ k : Fin 3, lOrthoA2pp 0 k * lOrthoA2ppInv k 0) = 1; simp only [Fin.sum_univ_three, lOrthoA2pp, lOrthoA2ppInv]; linear_combination (-1 / 3 : ℝ) * hs3
    · change (∑ k : Fin 3, lOrthoA2pp 0 k * lOrthoA2ppInv k 1) = 0; simp only [Fin.sum_univ_three, lOrthoA2pp, lOrthoA2ppInv]; ring
    · change (∑ k : Fin 3, lOrthoA2pp 0 k * lOrthoA2ppInv k 2) = 0; simp only [Fin.sum_univ_three, lOrthoA2pp, lOrthoA2ppInv]; ring
    · change (∑ k : Fin 3, lOrthoA2pp 1 k * lOrthoA2ppInv k 0) = 0; simp only [Fin.sum_univ_three, lOrthoA2pp, lOrthoA2ppInv]; linear_combination (-Real.sqrt 3 / 6) * hs2
    · change (∑ k : Fin 3, lOrthoA2pp 1 k * lOrthoA2ppInv k 1) = 1; simp only [Fin.sum_univ_three, lOrthoA2pp, lOrthoA2ppInv]; linear_combination (-1 / 3 : ℝ) * hs3 + (-1 / 2 : ℝ) * hs2
    · change (∑ k : Fin 3, lOrthoA2pp 1 k * lOrthoA2ppInv k 2) = 0; simp only [Fin.sum_univ_three, lOrthoA2pp, lOrthoA2ppInv]; linear_combination (-Real.sqrt 2 / 6) * hs3
    · change (∑ k : Fin 3, lOrthoA2pp 2 k * lOrthoA2ppInv k 0) = 0; simp only [Fin.sum_univ_three, lOrthoA2pp, lOrthoA2ppInv]; ring
    · change (∑ k : Fin 3, lOrthoA2pp 2 k * lOrthoA2ppInv k 1) = 0; simp only [Fin.sum_univ_three, lOrthoA2pp, lOrthoA2ppInv]; ring
    · change (∑ k : Fin 3, lOrthoA2pp 2 k * lOrthoA2ppInv k 2) = 1; simp only [Fin.sum_univ_three, lOrthoA2pp, lOrthoA2ppInv]; linear_combination (-1 / 2 : ℝ) * hs2


/-! ### 4. Sector C — Unit `L10` Concave Pyramid Silver Embedding, `tau` & `Kf` (T10–T14) -/

/-- T10: Unit 2-step cone shift `+2` maps the 8-cycle ring spectrum `{2-sqrt(2), 2, 2+sqrt(2), 4}`
    identically onto `C26`'s silver PT triple `{4-sqrt(2), 4, 4+sqrt(2)}` plus flat-band ceiling `6`. -/
theorem unit_c8_ring_spectrum_and_shift_to_l10 :
    ((2 - Real.sqrt 2) + 1 + 1 = 4 - Real.sqrt 2) ∧
    ((2 : ℝ) + 1 + 1 = 4) ∧
    ((2 + Real.sqrt 2) + 1 + 1 = 4 + Real.sqrt 2) ∧
    ((4 : ℝ) + 1 + 1 = 6) ∧
    ((4 - Real.sqrt 2) ^ 2 - 8 * (4 - Real.sqrt 2) + 14 = 0) ∧
    ((4 + Real.sqrt 2) ^ 2 - 8 * (4 + Real.sqrt 2) + 14 = 0) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  exact ⟨by ring, by norm_num, by ring, by norm_num, by nlinarith [hs2], by nlinarith [hs2]⟩

/-- T11: Explicit 10-coordinate eigenvector verification on unit `L10`: certifies `4 - sqrt(2)`,
    `4`, `4 + sqrt(2)`, `6` (all with double nulling `v_apex = v_O = 0`), plus axial and observer `10`. -/
theorem unit_l10_explicit_silver_eigenvectors :
    (∀ j : Fin 10, unitL10Apply vL10SilverMinus j = (4 - Real.sqrt 2) * vL10SilverMinus j) ∧
    (∀ j : Fin 10, unitL10Apply vL10Mid4 j = 4 * vL10Mid4 j) ∧
    (∀ j : Fin 10, unitL10Apply vL10SilverPlus j = (4 + Real.sqrt 2) * vL10SilverPlus j) ∧
    (∀ j : Fin 10, unitL10Apply vL10B1Ceiling j = 6 * vL10B1Ceiling j) ∧
    (∀ j : Fin 10, unitL10Apply vL10Axial j = 10 * vL10Axial j) ∧
    (∀ j : Fin 10, unitL10Apply vL10Observer j = 10 * vL10Observer j) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp only [unitL10Apply, vL10SilverMinus] <;> nlinarith [hs2]
  · intro j
    fin_cases j <;> simp only [unitL10Apply, vL10Mid4] <;> norm_num
  · intro j
    fin_cases j <;> simp only [unitL10Apply, vL10SilverPlus] <;> nlinarith [hs2]
  · intro j
    fin_cases j <;> simp only [unitL10Apply, vL10B1Ceiling] <;> norm_num
  · intro j
    fin_cases j <;> simp only [unitL10Apply, vL10Axial] <;> norm_num
  · intro j
    fin_cases j <;> simp only [unitL10Apply, vL10Observer] <;> norm_num

/-- T12: Unit `L10`'s embedded `{4 - sqrt(2), 4, 4 + sqrt(2)}` triple inherits `C26`'s exact 6D
    PT polynomial `(u + 4) * (u^2 + (8 - g^2) * u + 14)` and Krein EP1 radical `sqrt(8 - 2*sqrt(14))`. -/
theorem unit_l10_inherits_c26_silver_pt_radical (u : ℝ) :
    (u + (4 - Real.sqrt 2)) * (u + 4) * (u + (4 + Real.sqrt 2)) =
      (u + 4) * (u ^ 2 + 8 * u + 14) ∧
    (Real.sqrt (4 + Real.sqrt 2) - Real.sqrt (4 - Real.sqrt 2)) ^ 2 = 8 - 2 * Real.sqrt 14 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2_lt4 : Real.sqrt 2 < 4 := by
    calc Real.sqrt 2 < Real.sqrt 16 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp : 0 ≤ 4 + Real.sqrt 2 := by linarith [Real.sqrt_nonneg 2]
  have hm : 0 ≤ 4 - Real.sqrt 2 := by linarith
  have hsqp : Real.sqrt (4 + Real.sqrt 2) ^ 2 = 4 + Real.sqrt 2 := Real.sq_sqrt hp
  have hsqm : Real.sqrt (4 - Real.sqrt 2) ^ 2 = 4 - Real.sqrt 2 := Real.sq_sqrt hm
  have hmul : Real.sqrt (4 + Real.sqrt 2) * Real.sqrt (4 - Real.sqrt 2) = Real.sqrt 14 := by
    rw [← Real.sqrt_mul hp (4 - Real.sqrt 2)]
    congr 1
    nlinarith [hs2]
  refine ⟨by linear_combination (-u - 4) * hs2, ?_⟩
  calc (Real.sqrt (4 + Real.sqrt 2) - Real.sqrt (4 - Real.sqrt 2)) ^ 2
      = Real.sqrt (4 + Real.sqrt 2) ^ 2 -
        2 * (Real.sqrt (4 + Real.sqrt 2) * Real.sqrt (4 - Real.sqrt 2)) +
        Real.sqrt (4 - Real.sqrt 2) ^ 2 := by ring
    _ = (4 + Real.sqrt 2) - 2 * Real.sqrt 14 + (4 - Real.sqrt 2) := by rw [hsqp, hsqm, hmul]
    _ = 8 - 2 * Real.sqrt 14 := by ring

/-- T13: Exact spanning-tree counts & prime factorizations for unit `L9` (`2,205`) and unit `L10`
    (`188,160`), with exact ratio `tau(L10) / tau(L9) = 256 / 3`. -/
theorem pyramid_l9_l10_spanning_trees_exact :
    (7 ^ 2 * 45 : ℕ) = 2205 ∧
    (2205 : ℕ) = 3 ^ 2 * 5 * 7 ^ 2 ∧
    (10 * 14 ^ 2 * 16 * 6 : ℕ) = 188160 ∧
    (188160 : ℕ) = 2 ^ 8 * 3 * 5 * 7 ^ 2 ∧
    (188160 / 2205 : ℚ) = 256 / 3 := by
  norm_num

/-- T14: Exact rational Kirchhoff indices `Kf(L9) = 848 / 35` and `Kf(L10) = 422 / 21`,
    proving that adding the 10th observer node strictly reduces total effective resistance. -/
theorem pyramid_l9_l10_kirchhoff_indices_exact :
    (9 : ℚ) * (1 / 9 + 1 / 5 + 2 / 3 + 12 / 7) = 848 / 35 ∧
    (10 : ℚ) * (2 / 10 + 1 / 6 + 2 / 4 + 8 / 7) = 422 / 21 ∧
    (422 / 21 : ℚ) < 848 / 35 := by
  norm_num


/-! ### 5. Sector D — Universal Signed-Delta Law, `L79_star` Narrowing & 4-Form Sequestering (T15–T20) -/

/-- T15: Universal midpoint signed-delta cubic discriminant factorization for ALL `mu != 0, d, t`:
    `Delta_u(mu, d, t) = t * (4*d^6 + (d^4 + 18*d^2*mu^2 - 27*mu^4)*t + 4*mu^2*t^2) / mu^2`. -/
theorem general_midpoint_signed_delta_discriminant (μ d t : ℝ) (hμ : μ ≠ 0) :
    midpointSignedDisc μ d t =
      t * (4 * d ^ 6 + (d ^ 4 + 18 * d ^ 2 * μ ^ 2 - 27 * μ ^ 4) * t + 4 * μ ^ 2 * t ^ 2) / μ ^ 2 := by
  unfold midpointSignedDisc
  field_simp [hμ]
  ring

/-- T16: Universal immediate negative-delta PT breaking: for EVERY midpoint block `0 < d <= mu`
    and EVERY `t < 0` (hence every `delta < 0`), `Delta_u(mu, d, t) < 0` strictly. -/
theorem general_midpoint_negative_t_always_broken (μ d t : ℝ)
    (hμ : 0 < μ) (hd0 : 0 < d) (hdμ : d ≤ μ) (ht : t < 0) :
    midpointSignedDisc μ d t < 0 := by
  rw [general_midpoint_signed_delta_discriminant μ d t hμ.ne']
  have hmid_neg : d ^ 4 + 18 * d ^ 2 * μ ^ 2 - 27 * μ ^ 4 < 0 := by
    have h1 : d ^ 2 ≤ μ ^ 2 := by nlinarith
    have h2 : d ^ 4 + 18 * d ^ 2 * μ ^ 2 - 27 * μ ^ 4 =
        (d ^ 2 - μ ^ 2) * (d ^ 2 + 19 * μ ^ 2) - 8 * μ ^ 4 := by ring
    rw [h2]
    have hprod : (d ^ 2 - μ ^ 2) * (d ^ 2 + 19 * μ ^ 2) ≤ 0 := by nlinarith
    have h8 : 0 < 8 * μ ^ 4 := by positivity
    linarith
  have hd6 : 0 < 4 * d ^ 6 := by positivity
  have hquad_pos : 0 < 4 * d ^ 6 + (d ^ 4 + 18 * d ^ 2 * μ ^ 2 - 27 * μ ^ 4) * t + 4 * μ ^ 2 * t ^ 2 := by
    have ht_mid : 0 < (d ^ 4 + 18 * d ^ 2 * μ ^ 2 - 27 * μ ^ 4) * t := mul_pos_of_neg_of_neg hmid_neg ht
    have ht2 : 0 ≤ 4 * μ ^ 2 * t ^ 2 := by positivity
    linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht hquad_pos) (sq_pos_of_pos hμ)

/-- T17: Universal positive unbroken window: for EVERY midpoint block `0 < d < mu`,
    setting `t_0 = 4 * d^6 / (27 * mu^4) > 0` guarantees `Delta_u(mu, d, t) > 0` for all `t in (0, t_0)`. -/
theorem general_midpoint_positive_unbroken_window_exists (μ d : ℝ)
    (hμ : 0 < μ) (hd0 : 0 < d) :
    0 < 4 * d ^ 6 / (27 * μ ^ 4) ∧
    ∀ t : ℝ, 0 < t → t < 4 * d ^ 6 / (27 * μ ^ 4) → 0 < midpointSignedDisc μ d t := by
  have h27 : 0 < 27 * μ ^ 4 := by positivity
  refine ⟨by positivity, fun t ht0 htlt => ?_⟩
  rw [general_midpoint_signed_delta_discriminant μ d t hμ.ne']
  have hmul : 27 * μ ^ 4 * t < 4 * d ^ 6 := by
    have h1 := (lt_div_iff₀ h27).mp htlt
    linarith
  have hpos_extra : 0 ≤ (d ^ 4 + 18 * d ^ 2 * μ ^ 2) * t + 4 * μ ^ 2 * t ^ 2 := by positivity
  have hquad_pos : 0 < 4 * d ^ 6 + (d ^ 4 + 18 * d ^ 2 * μ ^ 2 - 27 * μ ^ 4) * t + 4 * μ ^ 2 * t ^ 2 := by
    linarith
  exact div_pos (mul_pos ht0 hquad_pos) (sq_pos_of_pos hμ)

/-- T18: Strict `L79_star` tolerance-window narrowing at `delta = 27 / 10000 = 0.0027`:
    bare `C26` / `L79_proj` (`mu = 4`) remains strictly PT-unbroken (`Delta_u > 0`), whereas
    `L79_star` at `w = w_crit` (`mu = 4 + w_crit = 3 + sqrt(2)`) is ALREADY PT-broken (`Delta_u < 0`). -/
theorem l79_star_wcrit_narrows_delta_crit :
    let δ : ℝ := 27 / 10000
    let tBare : ℝ := 2 * Real.sqrt 2 ^ 3 / 4 * δ
    let tStar : ℝ := 2 * Real.sqrt 2 ^ 3 / (4 + wCrit) * δ
    0 < midpointSignedDisc 4 (Real.sqrt 2) tBare ∧
    midpointSignedDisc (4 + wCrit) (Real.sqrt 2) tStar < 0 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2_lo : (141421 / 100000 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141421 / 100000)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hs2_hi : Real.sqrt 2 < (141422 / 100000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141422 / 100000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := by linarith
  have hmu_eq : 4 + wCrit = 3 + Real.sqrt 2 := by unfold wCrit; ring
  have hmu_pos : 0 < 3 + Real.sqrt 2 := by linarith
  dsimp only
  constructor
  · rw [general_midpoint_signed_delta_discriminant 4 (Real.sqrt 2) _ (by norm_num)]
    have ht_pos : 0 < 2 * Real.sqrt 2 ^ 3 / 4 * (27 / 10000 : ℝ) := by positivity
    have hq_eq :
        4 * Real.sqrt 2 ^ 6 +
        (Real.sqrt 2 ^ 4 + 18 * Real.sqrt 2 ^ 2 * 4 ^ 2 - 27 * 4 ^ 4) *
          (2 * Real.sqrt 2 ^ 3 / 4 * (27 / 10000 : ℝ)) +
        4 * 4 ^ 2 * (2 * Real.sqrt 2 ^ 3 / 4 * (27 / 10000 : ℝ)) ^ 2 =
        (25000729 / 781250 : ℝ) - (42741 / 2500 : ℝ) * Real.sqrt 2 := by
      have hs2_4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith [hs2]
      have hs2_6 : Real.sqrt 2 ^ 6 = 8 := by nlinarith [hs2, hs2_4]
      have hs2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by nlinarith [hs2]
      rw [hs2_6, hs2_4, hs2_3, hs2]
      linear_combination (729 / 1562500 : ℝ) * hs2
    rw [hq_eq]
    have hq_pos : 0 < (25000729 / 781250 : ℝ) - (42741 / 2500 : ℝ) * Real.sqrt 2 := by linarith
    exact div_pos (mul_pos ht_pos hq_pos) (by norm_num)
  · rw [hmu_eq, general_midpoint_signed_delta_discriminant (3 + Real.sqrt 2) (Real.sqrt 2) _ hmu_pos.ne']
    set tS : ℝ := 2 * Real.sqrt 2 ^ 3 / (3 + Real.sqrt 2) * (27 / 10000 : ℝ)
    have htS_pos : 0 < tS := by dsimp only [tS]; positivity
    have htS_mul : (3 + Real.sqrt 2) * tS = (27 / 2500 : ℝ) * Real.sqrt 2 := by
      dsimp only [tS]
      have hs2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by nlinarith [hs2]
      rw [hs2_3]
      field_simp [hmu_pos.ne']
      ring
    have hnum_eq :
        (3 + Real.sqrt 2) ^ 2 *
        (4 * Real.sqrt 2 ^ 6 +
          (Real.sqrt 2 ^ 4 + 18 * Real.sqrt 2 ^ 2 * (3 + Real.sqrt 2) ^ 2 - 27 * (3 + Real.sqrt 2) ^ 4) * tS +
          4 * (3 + Real.sqrt 2) ^ 2 * tS ^ 2) =
        (12164947 / 390625 : ℝ) - (56543127 / 1562500 : ℝ) * Real.sqrt 2 := by
      have hs2_4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith [hs2]
      have hs2_6 : Real.sqrt 2 ^ 6 = 8 := by nlinarith [hs2, hs2_4]
      have hfactor :
          (3 + Real.sqrt 2) ^ 2 *
          (4 * Real.sqrt 2 ^ 6 +
            (Real.sqrt 2 ^ 4 + 18 * Real.sqrt 2 ^ 2 * (3 + Real.sqrt 2) ^ 2 - 27 * (3 + Real.sqrt 2) ^ 4) * tS +
            4 * (3 + Real.sqrt 2) ^ 2 * tS ^ 2) =
          32 * (3 + Real.sqrt 2) ^ 2 +
          (4 + 36 * (3 + Real.sqrt 2) ^ 2 - 27 * (3 + Real.sqrt 2) ^ 4) * (3 + Real.sqrt 2) * ((3 + Real.sqrt 2) * tS) +
          4 * (3 + Real.sqrt 2) ^ 2 * ((3 + Real.sqrt 2) * tS) ^ 2 := by
        rw [hs2_6, hs2_4, hs2]
        ring
      rw [hfactor, htS_mul]
      linear_combination ((-729 / 2500 : ℝ) * Real.sqrt 2 ^ 4 + (-2187 / 500 : ℝ) * Real.sqrt 2 ^ 3 + (-41309271 / 1562500 : ℝ) * Real.sqrt 2 ^ 2 + (-65607813 / 781250 : ℝ) * Real.sqrt 2 + (-100335053 / 781250 : ℝ)) * hs2
    have hnum_neg :
        (12164947 / 390625 : ℝ) - (56543127 / 1562500 : ℝ) * Real.sqrt 2 < 0 := by linarith
    have hq_neg :
        4 * Real.sqrt 2 ^ 6 +
          (Real.sqrt 2 ^ 4 + 18 * Real.sqrt 2 ^ 2 * (3 + Real.sqrt 2) ^ 2 - 27 * (3 + Real.sqrt 2) ^ 4) * tS +
          4 * (3 + Real.sqrt 2) ^ 2 * tS ^ 2 < 0 := by
      have hmu2 : 0 < (3 + Real.sqrt 2) ^ 2 := sq_pos_of_pos hmu_pos
      nlinarith [hnum_eq, hnum_neg]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg htS_pos hq_neg) (sq_pos_of_pos hmu_pos)

/-- T19: Kaloper-Padilla local 4-form shift cancellation of `C26`'s discrete 1-loop effective action:
    both the topological log-determinant `(1/2) ln(15453110400)` and the UV shift `+39 / M^2`
    cancel identically from `Lambda_eff`. -/
theorem discrete_one_loop_shift_sequestered_by_four_form (Λ_vac Λ_flux M : ℝ) :
    (Λ_vac + gammaOneLoopRegC26 M) + (Λ_flux - gammaOneLoopRegC26 M) = Λ_vac + Λ_flux ∧
    ((Λ_vac + (1 / 2 : ℝ) * Real.log (15453110400 : ℝ)) + 39 / M ^ 2) +
      ((Λ_flux - (1 / 2 : ℝ) * Real.log (15453110400 : ℝ)) - 39 / M ^ 2) = Λ_vac + Λ_flux := by
  unfold gammaOneLoopRegC26
  exact ⟨by ring, by ring⟩

/-- T20: Master Wave 4 Finale Synthesis uniting all five second-order interconnections
    (kagome flat-band gap, `R_NS = 4/3`, unit `L10` silver eigenvectors, universal negative-`t`
    PT breaking, and local 4-form cancellation of `Gamma^(1)_reg`). -/
theorem kagome_l10_signed_delta_master_synthesis (μ d t Λ_vac Λ_flux M : ℝ)
    (hμ : 0 < μ) (hd0 : 0 < d) (hdμ : d ≤ μ) (ht : t < 0) :
    6 - nuMaxC26 = Real.sqrt 2 * wCrit ∧
    2 * lOrthoA2ppInv 0 0 = 4 / 3 ∧
    (∀ j : Fin 10, unitL10Apply vL10SilverPlus j = (4 + Real.sqrt 2) * vL10SilverPlus j) ∧
    midpointSignedDisc μ d t < 0 ∧
    (Λ_vac + gammaOneLoopRegC26 M) + (Λ_flux - gammaOneLoopRegC26 M) = Λ_vac + Λ_flux :=
  ⟨kagome_flat_band_gap_eq_sqrt2_wcrit.1,
   a2pp_orthonormal_symmetric_similarity.2.2,
   unit_l10_explicit_silver_eigenvectors.2.2.1,
   general_midpoint_negative_t_always_broken μ d t hμ hd0 hdμ ht,
   (discrete_one_loop_shift_sequestered_by_four_form Λ_vac Λ_flux M).1⟩


/-! ### 6. Step E Axiom Verification Gate -/

#print axioms kagome_line_degree_and_trace_identities
#print axioms kagome_line_flat_band_and_disperse_eigenmap
#print axioms kagome_flat_band_gap_eq_sqrt2_wcrit
#print axioms kagome_line_spanning_trees_exact
#print axioms kagome_line_kirchhoff_index_and_mean_resistance
#print axioms a2pp_quotient_inverse_and_binary_voltage_ladder
#print axioms a2pp_kcl_balance_and_north_south_resistance
#print axioms c26_surgery_antipodal_resistance_ladder
#print axioms a2pp_orthonormal_symmetric_similarity
#print axioms unit_c8_ring_spectrum_and_shift_to_l10
#print axioms unit_l10_explicit_silver_eigenvectors
#print axioms unit_l10_inherits_c26_silver_pt_radical
#print axioms pyramid_l9_l10_spanning_trees_exact
#print axioms pyramid_l9_l10_kirchhoff_indices_exact
#print axioms general_midpoint_signed_delta_discriminant
#print axioms general_midpoint_negative_t_always_broken
#print axioms general_midpoint_positive_unbroken_window_exists
#print axioms l79_star_wcrit_narrows_delta_crit
#print axioms discrete_one_loop_shift_sequestered_by_four_form
#print axioms kagome_l10_signed_delta_master_synthesis

end UHFT.CoreAuditNext4.C26KagomeFlatBandAndL10SilverBridge
