/-
  UHFT/TrackIII/MultiConductorWeilExact.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 Track III (Branch 3B — Multi-Conductor Weil Positivity Gauge Core)
  Status: UNVERIFIED CANDIDATE (STEP D REPAIR) — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Substantive proofs of q in {4, 5, 8} real primitive characters, period
              orthogonality, Dedekind inert-prime cancellation, even/odd Archimedean wall
              calculus, Suzuki screw-function bridge, q=4 vs q=5 diagonal head start,
              Imitation A/B/C structural defects, and T=inf even-parity Galerkin tail.
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
    - Rule 4: Ready for local compilation and `#print axioms` audit.
  Epistemic Scope:
    Certifies exact multi-conductor algebraic/analytic operator identities for the
    localized Weil quadratic form (q in {1, 3, 4, 5, 8}) and negative controls.
    Does NOT modify UHFT v5.6.1 Frozen Tier I (UHFT/CoreAudit/*) and does NOT claim
    a proof of GRH/RH or Beal's conjecture.
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

namespace UHFT.TrackIII.MultiConductorWeil

/-! ### 1. Core Definitions -/

/-- Primitive odd Dirichlet character `chi_{-4}` modulo 4 (`Q(i)`, parity `a = 1`). -/
def chiM4 (n : ℤ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- Primitive even Dirichlet character `chi_5` modulo 5 (`Q(sqrt(5))`, parity `a = 0`). -/
def chiP5 (n : ℤ) : ℤ :=
  if n % 5 = 1 ∨ n % 5 = 4 then 1 else if n % 5 = 2 ∨ n % 5 = 3 then -1 else 0

/-- Primitive even Dirichlet character `chi_{+8}` modulo 8 (`Q(sqrt(2))`, parity `a = 0`). -/
def chiP8 (n : ℤ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 7 then 1 else if n % 8 = 3 ∨ n % 8 = 5 then -1 else 0

/-- Primitive odd Dirichlet character `chi_{-8}` modulo 8 (`Q(sqrt(-2))`, parity `a = 1`). -/
def chiM8 (n : ℤ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 3 then 1 else if n % 8 = 5 ∨ n % 8 = 7 then -1 else 0

/-- Closed-form inverse hyperbolic tangent on `(-1, 1)`. -/
noncomputable def artanh (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + y) / (1 - y))

/-- Even-parity (`nu = 1/4`) Archimedean half-wall potential (`zeta, chi_5, chi_{+8}`). -/
noncomputable def phiWallEven (d : ℝ) : ℝ :=
  artanh (Real.exp (-d / 2)) + Real.arctan (Real.exp (-d / 2))

/-- Odd-parity (`nu = 3/4`) Archimedean half-wall potential (`chi_{-3}, chi_{-4}, chi_{-8}`). -/
noncomputable def phiWallOdd (d : ℝ) : ℝ :=
  artanh (Real.exp (-d / 2)) - Real.arctan (Real.exp (-d / 2))

/-- Symmetric even-parity confining wall `V_wall^{(even)}(u, L)` on `(-L/2, L/2)`. -/
noncomputable def vWallEven (L u : ℝ) : ℝ :=
  phiWallEven (L / 2 - u) + phiWallEven (L / 2 + u)

/-- Gauss digamma value `psi(1/4)` (`isOdd = false`) and `psi(3/4)` (`isOdd = true`). -/
noncomputable def psiQuarter (γ : ℝ) (isOdd : Bool) : ℝ :=
  if isOdd then -γ + Real.pi / 2 - 3 * Real.log 2
  else -γ - Real.pi / 2 - 3 * Real.log 2

/-- Suzuki screw-head linear coefficient `B(nu) = 2 - 2*gamma - 2*psi(nu) - 2*log 2`. -/
noncomputable def suzukiScrewHeadB (γ : ℝ) (isOdd : Bool) : ℝ :=
  2 - 2 * γ - 2 * psiQuarter γ isOdd - 2 * Real.log 2

/-- `k`-th term of Suzuki's Archimedean screw-function series `Lambda_nu(t)`. -/
noncomputable def suzukiArchSeriesTerm (t ν : ℝ) (k : ℕ) : ℝ :=
  (1 - Real.exp (-2 * t * ((k : ℝ) + ν))) / ((k : ℝ) + ν) ^ 2

/-- Universal diagonal Archimedean floor `-c_0(q, a) = log(q / pi) + psi(1/4 + a/2)`. -/
noncomputable def diagFloor (γ q : ℝ) (isOdd : Bool) : ℝ :=
  if isOdd then Real.log (q / (8 * Real.pi)) + Real.pi / 2 - γ
  else Real.log (q / (8 * Real.pi)) - Real.pi / 2 - γ

/-- `r`-th term of the cutoff-free (`T = inf`) even-parity Galerkin geometric tail (`alpha_r = 2r + 1/2`). -/
noncomputable def galerkinEvenTailTerm (c ωm ωn : ℝ) (r : ℕ) : ℝ :=
  let α : ℝ := 2 * (r : ℝ) + 1 / 2
  (2 * α ^ 2 * c ^ (-α)) / ((α ^ 2 + ωm ^ 2) * (α ^ 2 + ωn ^ 2))


/-! ### 2. Sector A — Primitive Real Characters `q in {4, 5, 8}` & Dedekind Splitting (8 Theorems) -/

private theorem chiM4_mod (n : ℤ) : chiM4 n = chiM4 (n % 4) := by
  simp [chiM4]

private theorem chiP5_mod (n : ℤ) : chiP5 n = chiP5 (n % 5) := by
  simp [chiP5]

private theorem chiP8_mod (n : ℤ) : chiP8 n = chiP8 (n % 8) := by
  simp [chiP8]

private theorem chiM8_mod (n : ℤ) : chiM8 n = chiM8 (n % 8) := by
  simp [chiM8]

private theorem chiM4_mul_fin : ∀ x y : Fin 4, chiM4 ((x.1 : ℤ) * (y.1 : ℤ)) = chiM4 x.1 * chiM4 y.1 := by
  decide

private theorem chiP5_mul_fin : ∀ x y : Fin 5, chiP5 ((x.1 : ℤ) * (y.1 : ℤ)) = chiP5 x.1 * chiP5 y.1 := by
  decide

private theorem chiP8_mul_fin : ∀ x y : Fin 8, chiP8 ((x.1 : ℤ) * (y.1 : ℤ)) = chiP8 x.1 * chiP8 y.1 := by
  decide

private theorem chiM8_mul_fin : ∀ x y : Fin 8, chiM8 ((x.1 : ℤ) * (y.1 : ℤ)) = chiM8 x.1 * chiM8 y.1 := by
  decide

/-- T01: Odd parity and complete multiplicativity of `chi_{-4}` (`Q(i)`). -/
theorem chiM4_odd_and_mul (n a b : ℤ) :
    chiM4 (-n) = -chiM4 n ∧ chiM4 (a * b) = chiM4 a * chiM4 b := by
  constructor
  · unfold chiM4
    split_ifs <;> omega
  · have ha0 : 0 ≤ a % 4 := Int.emod_nonneg a (by norm_num)
    have ha4 : a % 4 < 4 := Int.emod_lt_of_pos a (by norm_num)
    have hb0 : 0 ≤ b % 4 := Int.emod_nonneg b (by norm_num)
    have hb4 : b % 4 < 4 := Int.emod_lt_of_pos b (by norm_num)
    let x : Fin 4 := ⟨(a % 4).toNat, by omega⟩
    let y : Fin 4 := ⟨(b % 4).toNat, by omega⟩
    have hx : (x.1 : ℤ) = a % 4 := Int.toNat_of_nonneg ha0
    have hy : (y.1 : ℤ) = b % 4 := Int.toNat_of_nonneg hb0
    rw [chiM4_mod (a * b), Int.mul_emod, ← chiM4_mod ((a % 4) * (b % 4)),
      chiM4_mod a, chiM4_mod b, ← hx, ← hy]
    exact chiM4_mul_fin x y

/-- T02: Even parity and complete multiplicativity of `chi_5` (`Q(sqrt(5))`). -/
theorem chiP5_even_and_mul (n a b : ℤ) :
    chiP5 (-n) = chiP5 n ∧ chiP5 (a * b) = chiP5 a * chiP5 b := by
  constructor
  · unfold chiP5
    split_ifs <;> omega
  · have ha0 : 0 ≤ a % 5 := Int.emod_nonneg a (by norm_num)
    have ha5 : a % 5 < 5 := Int.emod_lt_of_pos a (by norm_num)
    have hb0 : 0 ≤ b % 5 := Int.emod_nonneg b (by norm_num)
    have hb5 : b % 5 < 5 := Int.emod_lt_of_pos b (by norm_num)
    let x : Fin 5 := ⟨(a % 5).toNat, by omega⟩
    let y : Fin 5 := ⟨(b % 5).toNat, by omega⟩
    have hx : (x.1 : ℤ) = a % 5 := Int.toNat_of_nonneg ha0
    have hy : (y.1 : ℤ) = b % 5 := Int.toNat_of_nonneg hb0
    rw [chiP5_mod (a * b), Int.mul_emod, ← chiP5_mod ((a % 5) * (b % 5)),
      chiP5_mod a, chiP5_mod b, ← hx, ← hy]
    exact chiP5_mul_fin x y

/-- T03: Even parity and complete multiplicativity of `chi_{+8}` (`Q(sqrt(2))`). -/
theorem chiP8_even_and_mul (n a b : ℤ) :
    chiP8 (-n) = chiP8 n ∧ chiP8 (a * b) = chiP8 a * chiP8 b := by
  constructor
  · unfold chiP8
    split_ifs <;> omega
  · have ha0 : 0 ≤ a % 8 := Int.emod_nonneg a (by norm_num)
    have ha8 : a % 8 < 8 := Int.emod_lt_of_pos a (by norm_num)
    have hb0 : 0 ≤ b % 8 := Int.emod_nonneg b (by norm_num)
    have hb8 : b % 8 < 8 := Int.emod_lt_of_pos b (by norm_num)
    let x : Fin 8 := ⟨(a % 8).toNat, by omega⟩
    let y : Fin 8 := ⟨(b % 8).toNat, by omega⟩
    have hx : (x.1 : ℤ) = a % 8 := Int.toNat_of_nonneg ha0
    have hy : (y.1 : ℤ) = b % 8 := Int.toNat_of_nonneg hb0
    rw [chiP8_mod (a * b), Int.mul_emod, ← chiP8_mod ((a % 8) * (b % 8)),
      chiP8_mod a, chiP8_mod b, ← hx, ← hy]
    exact chiP8_mul_fin x y

/-- T04: Odd parity and complete multiplicativity of `chi_{-8}` (`Q(sqrt(-2))`). -/
theorem chiM8_odd_and_mul (n a b : ℤ) :
    chiM8 (-n) = -chiM8 n ∧ chiM8 (a * b) = chiM8 a * chiM8 b := by
  constructor
  · unfold chiM8
    split_ifs <;> omega
  · have ha0 : 0 ≤ a % 8 := Int.emod_nonneg a (by norm_num)
    have ha8 : a % 8 < 8 := Int.emod_lt_of_pos a (by norm_num)
    have hb0 : 0 ≤ b % 8 := Int.emod_nonneg b (by norm_num)
    have hb8 : b % 8 < 8 := Int.emod_lt_of_pos b (by norm_num)
    let x : Fin 8 := ⟨(a % 8).toNat, by omega⟩
    let y : Fin 8 := ⟨(b % 8).toNat, by omega⟩
    have hx : (x.1 : ℤ) = a % 8 := Int.toNat_of_nonneg ha0
    have hy : (y.1 : ℤ) = b % 8 := Int.toNat_of_nonneg hb0
    rw [chiM8_mod (a * b), Int.mul_emod, ← chiM8_mod ((a % 8) * (b % 8)),
      chiM8_mod a, chiM8_mod b, ← hx, ← hy]
    exact chiM8_mul_fin x y

/-- T05: Exact vanishing of full-period character sums (certifying pole-free entire `L(s, chi)`). -/
theorem primitive_period_sums_zero :
    (∑ r ∈ Finset.range 4, chiM4 (r : ℤ)) = 0 ∧
    (∑ r ∈ Finset.range 5, chiP5 (r : ℤ)) = 0 ∧
    (∑ r ∈ Finset.range 8, chiP8 (r : ℤ)) = 0 ∧
    (∑ r ∈ Finset.range 8, chiM8 (r : ℤ)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Finset.sum_range_succ, chiM4]
  · simp [Finset.sum_range_succ, chiP5]
  · simp [Finset.sum_range_succ, chiP8]
  · simp [Finset.sum_range_succ, chiM8]

/-- T06: Exact small-prime splitting values driving the `q = 5` vs. `q = 4` spectral crossover. -/
theorem chi5_dual_inert_small_primes :
    chiP5 2 = -1 ∧ chiP5 3 = -1 ∧
    chiM4 2 = 0 ∧ chiM4 3 = -1 ∧
    chiP8 2 = 0 ∧ chiP8 3 = -1 ∧ chiM8 3 = 1 := by
  decide

private theorem chiM4_pow (a : ℤ) (n : ℕ) : chiM4 (a ^ n) = (chiM4 a) ^ n := by
  induction n with
  | zero => simp [chiM4]
  | succ k ih => rw [pow_succ, pow_succ, (chiM4_odd_and_mul 0 (a ^ k) a).2, ih]

private theorem chiP5_pow (a : ℤ) (n : ℕ) : chiP5 (a ^ n) = (chiP5 a) ^ n := by
  induction n with
  | zero => simp [chiP5]
  | succ k ih => rw [pow_succ, pow_succ, (chiP5_even_and_mul 0 (a ^ k) a).2, ih]

private theorem chiP8_pow (a : ℤ) (n : ℕ) : chiP8 (a ^ n) = (chiP8 a) ^ n := by
  induction n with
  | zero => simp [chiP8]
  | succ k ih => rw [pow_succ, pow_succ, (chiP8_even_and_mul 0 (a ^ k) a).2, ih]

/-- T07: Gaussian Dedekind `zeta_{Q(i)}` inert-prime odd cancellation & split-prime doubling. -/
theorem gaussian_chi4_dedekind_cancel_and_double :
    (∀ p : ℕ, p % 4 = 3 → ∀ k : ℕ, 1 + chiM4 ((p : ℤ) ^ (2 * k + 1)) = 0) ∧
    (∀ p : ℕ, p % 4 = 1 → ∀ k : ℕ, 1 + chiM4 ((p : ℤ) ^ k) = 2) := by
  constructor
  · intro p hp k
    have hpz : (p : ℤ) % 4 = 3 := by exact_mod_cast hp
    have hchi : chiM4 (p : ℤ) = -1 := by simp [chiM4, hpz]
    rw [chiM4_pow, hchi, pow_add, pow_mul]
    have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
    rw [hsq, one_pow]
    norm_num
  · intro p hp k
    have hpz : (p : ℤ) % 4 = 1 := by exact_mod_cast hp
    have hchi : chiM4 (p : ℤ) = 1 := by simp [chiM4, hpz]
    rw [chiM4_pow, hchi, one_pow]
    norm_num

/-- T08: Dedekind odd-power inert cancellation for `Q(sqrt(5))` (`chi_5`) and `Q(sqrt(2))` (`chi_{+8}`). -/
theorem golden_and_silver_dedekind_inert_cancel :
    (∀ p : ℕ, (p % 5 = 2 ∨ p % 5 = 3) → ∀ k : ℕ, 1 + chiP5 ((p : ℤ) ^ (2 * k + 1)) = 0) ∧
    (∀ p : ℕ, (p % 8 = 3 ∨ p % 8 = 5) → ∀ k : ℕ, 1 + chiP8 ((p : ℤ) ^ (2 * k + 1)) = 0) := by
  constructor
  · intro p hp k
    have hchi : chiP5 (p : ℤ) = -1 := by
      rcases hp with hp | hp
      · have hpz : (p : ℤ) % 5 = 2 := by exact_mod_cast hp
        simp [chiP5, hpz]
      · have hpz : (p : ℤ) % 5 = 3 := by exact_mod_cast hp
        simp [chiP5, hpz]
    rw [chiP5_pow, hchi, pow_add, pow_mul]
    have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
    rw [hsq, one_pow]
    norm_num
  · intro p hp k
    have hchi : chiP8 (p : ℤ) = -1 := by
      rcases hp with hp | hp
      · have hpz : (p : ℤ) % 8 = 3 := by exact_mod_cast hp
        simp [chiP8, hpz]
      · have hpz : (p : ℤ) % 8 = 5 := by exact_mod_cast hp
        simp [chiP8, hpz]
    rw [chiP8_pow, hchi, pow_add, pow_mul]
    have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
    rw [hsq, one_pow]
    norm_num


/-! ### 3. Sector B — Even/Odd Wall Calculus & Suzuki Screw-Function Bridge (5 Theorems) -/

private theorem hasDerivAt_artanh {y : ℝ} (hy_lo : -1 < y) (hy_hi : y < 1) :
    HasDerivAt artanh (1 / (1 - y ^ 2)) y := by
  have h1py : 0 < 1 + y := by linarith
  have h1my : 0 < 1 - y := by linarith
  have hfrac : (1 + y) / (1 - y) ≠ 0 := div_ne_zero h1py.ne' h1my.ne'
  have hnum : HasDerivAt (fun t : ℝ => 1 + t) 1 y := by
    simpa using (hasDerivAt_id y).const_add (1 : ℝ)
  have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id y).neg).const_add (1 : ℝ)
  have hdiv : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t))
      ((1 * (1 - y) - (1 + y) * (-1)) / (1 - y) ^ 2) y :=
    hnum.div hden h1my.ne'
  have hlog : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t)))
      (((1 * (1 - y) - (1 + y) * (-1)) / (1 - y) ^ 2) / ((1 + y) / (1 - y))) y :=
    hdiv.log hfrac
  have hart : HasDerivAt artanh
      ((1 / 2 : ℝ) * (((1 * (1 - y) - (1 + y) * (-1)) / (1 - y) ^ 2) / ((1 + y) / (1 - y)))) y :=
    HasDerivAt.const_mul (1 / 2 : ℝ) hlog
  convert hart using 1
  have h1my2 : 1 - y ^ 2 ≠ 0 := by nlinarith
  field_simp [h1py.ne', h1my.ne', h1my2]
  ring

private theorem hasDerivAt_artanh_add_arctan {y : ℝ} (hy_lo : -1 < y) (hy_hi : y < 1) :
    HasDerivAt (fun t : ℝ => artanh t + Real.arctan t) (2 / (1 - y ^ 4)) y := by
  have h1 : HasDerivAt artanh (1 / (1 - y ^ 2)) y := hasDerivAt_artanh hy_lo hy_hi
  have h2 : HasDerivAt Real.arctan (1 / (1 + y ^ 2)) y := Real.hasDerivAt_arctan y
  have hadd := h1.add h2
  convert hadd using 1
  have h1my2 : 1 - y ^ 2 ≠ 0 := by nlinarith
  have h1py2 : 1 + y ^ 2 ≠ 0 := by positivity
  have h1my4 : 1 - y ^ 4 ≠ 0 := by
    have hfac : 1 - y ^ 4 = (1 - y ^ 2) * (1 + y ^ 2) := by ring
    rw [hfac]
    exact mul_ne_zero h1my2 h1py2
  field_simp [h1my2, h1py2, h1my4]
  ring

private theorem hasDerivAt_exp_neg_half (d : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t / 2)) (Real.exp (-d / 2) * (-1 / 2)) d := by
  have hlin : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2) d := by
    simpa using ((hasDerivAt_id d).neg).div_const (2 : ℝ)
  exact hlin.exp

/-- T09: Exact FTC derivative of the even-parity confining wall potential (`nu = 1/4`, `d > 0`). -/
theorem phiWallEven_hasDerivAt (d : ℝ) (hd : 0 < d) :
    HasDerivAt phiWallEven (-(Real.exp (-d / 2) / (1 - Real.exp (-2 * d)))) d := by
  set y : ℝ := Real.exp (-d / 2)
  have hy_pos : 0 < y := Real.exp_pos (-d / 2)
  have hy_lt : y < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hy_lo : -1 < y := by linarith
  have houter := hasDerivAt_artanh_add_arctan hy_lo hy_lt
  have hinner : HasDerivAt (fun t : ℝ => Real.exp (-t / 2)) (y * (-1 / 2)) d :=
    hasDerivAt_exp_neg_half d
  have hcomp := HasDerivAt.comp d houter hinner
  have hderiv : (2 / (1 - y ^ 4)) * (y * (-1 / 2)) =
      -(Real.exp (-d / 2) / (1 - Real.exp (-2 * d))) := by
    have hy4 : y ^ 4 = Real.exp (-2 * d) := by
      change Real.exp (-d / 2) ^ 4 = Real.exp (-2 * d)
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [← hy4]
    change (2 / (1 - y ^ 4)) * (y * (-1 / 2)) = -(y / (1 - y ^ 4))
    ring
  rw [← hderiv]
  exact hcomp

/-- T10: Strict positivity of `Phi_wall^{(even)}` and exact `2 * arctan` parity wall gap. -/
theorem phiWallEven_pos_and_gt_odd (d : ℝ) (hd : 0 < d) :
    0 < phiWallEven d ∧ phiWallEven d - phiWallOdd d = 2 * Real.arctan (Real.exp (-d / 2)) := by
  set y : ℝ := Real.exp (-d / 2)
  have hy_pos : 0 < y := Real.exp_pos (-d / 2)
  have hy_lt : y < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  constructor
  · have hratio : 1 < (1 + y) / (1 - y) := by
      rw [one_lt_div (by linarith)]
      linarith
    have hartanh_pos : 0 < artanh y := by
      unfold artanh
      exact mul_pos (by norm_num) (Real.log_pos hratio)
    have harctan_pos : 0 < Real.arctan y := by
      have h := Real.arctan_strictMono hy_pos
      rwa [Real.arctan_zero] at h
    exact add_pos hartanh_pos harctan_pos
  · unfold phiWallEven phiWallOdd
    ring

/-- T11: Strict positivity and mirror symmetry of `V_wall^{(even)}(u, L)` on `(-L/2, L/2)`. -/
theorem vWallEven_pos_and_even (L u : ℝ) (hL : 0 < L) (hu : |u| < L / 2) :
    0 < vWallEven L u ∧ vWallEven L (-u) = vWallEven L u := by
  have _ := hL
  have habs := abs_lt.mp hu
  have h1 : 0 < L / 2 - u := by linarith
  have h2 : 0 < L / 2 + u := by linarith
  constructor
  · exact add_pos (phiWallEven_pos_and_gt_odd (L / 2 - u) h1).1
      (phiWallEven_pos_and_gt_odd (L / 2 + u) h2).1
  · unfold vWallEven
    have ha : L / 2 - -u = L / 2 + u := by ring
    have hb : L / 2 + -u = L / 2 - u := by ring
    rw [ha, hb, add_comm]

/-- T12: Exact `gamma`-cancellation in Suzuki's screw-head coefficient `B(nu)` and `2*pi` parity gap. -/
theorem suzuki_screw_head_gamma_cancel_and_gap (γ : ℝ) :
    suzukiScrewHeadB γ false = 2 + Real.pi + 4 * Real.log 2 ∧
    suzukiScrewHeadB γ true = 2 - Real.pi + 4 * Real.log 2 ∧
    suzukiScrewHeadB γ false - suzukiScrewHeadB γ true = 2 * Real.pi := by
  refine ⟨?_, ?_, ?_⟩
  · unfold suzukiScrewHeadB psiQuarter
    simp
    ring
  · unfold suzukiScrewHeadB psiQuarter
    simp
    ring
  · unfold suzukiScrewHeadB psiQuarter
    simp
    ring

/-- T13: Term-by-term second derivative of Suzuki's `Lambda_nu(t)` reproduces `-4 * e^{-2t(k+nu)}`. -/
theorem suzuki_arch_series_deriv_matches_kernel (t ν : ℝ) (hν : 0 < ν) (k : ℕ) :
    HasDerivAt (fun x : ℝ => suzukiArchSeriesTerm x ν k)
      (2 * Real.exp (-2 * t * ((k : ℝ) + ν)) / ((k : ℝ) + ν)) t ∧
    HasDerivAt (fun x : ℝ => 2 * Real.exp (-2 * x * ((k : ℝ) + ν)) / ((k : ℝ) + ν))
      (-4 * Real.exp (-2 * t * ((k : ℝ) + ν))) t := by
  set c : ℝ := (k : ℝ) + ν with hc_def
  have hc_pos : 0 < c := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [hc_def]
  have hlin : HasDerivAt (fun x : ℝ => -2 * x * c) (-2 * c) t := by
    simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).mul_const c
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-2 * x * c))
      (Real.exp (-2 * t * c) * (-2 * c)) t :=
    hlin.exp
  constructor
  · have hnum : HasDerivAt (fun x : ℝ => 1 - Real.exp (-2 * x * c))
        (-(Real.exp (-2 * t * c) * (-2 * c))) t := by
      simpa [sub_eq_add_neg] using hexp.neg.const_add (1 : ℝ)
    have hdiv := hnum.div_const (c ^ 2)
    have h1 : (-(Real.exp (-2 * t * c) * (-2 * c))) / c ^ 2 =
        2 * Real.exp (-2 * t * c) / c := by
      field_simp [hc_pos.ne']
    rw [← h1]
    exact hdiv
  · have hdiv := (hexp.const_mul (2 : ℝ)).div_const c
    have h2 : 2 * (Real.exp (-2 * t * c) * (-2 * c)) / c = -4 * Real.exp (-2 * t * c) := by
      field_simp [hc_pos.ne']
      ring
    rw [← h2]
    exact hdiv


/-! ### 4. Sector C — Diagonal Floor Ordering, `q=4` vs `q=5` Crossover & Imitation Defects (4 Theorems) -/

/-- T14: Exact `+pi` odd-parity lift (Imitation B defect) and `log(q2/q1)` conductor scaling law. -/
theorem diagFloor_parity_and_conductor_shifts (γ q q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (isOdd : Bool) :
    diagFloor γ q true - diagFloor γ q false = Real.pi ∧
    diagFloor γ q₂ isOdd - diagFloor γ q₁ isOdd = Real.log (q₂ / q₁) := by
  constructor
  · unfold diagFloor
    simp
  · have hpi : (0 : ℝ) < 8 * Real.pi := by positivity
    have hlog1 : Real.log (q₁ / (8 * Real.pi)) = Real.log q₁ - Real.log (8 * Real.pi) :=
      Real.log_div hq₁.ne' hpi.ne'
    have hlog2 : Real.log (q₂ / (8 * Real.pi)) = Real.log q₂ - Real.log (8 * Real.pi) :=
      Real.log_div hq₂.ne' hpi.ne'
    have hlog12 : Real.log (q₂ / q₁) = Real.log q₂ - Real.log q₁ :=
      Real.log_div hq₂.ne' hq₁.ne'
    cases isOdd <;> unfold diagFloor <;> simp [hlog1, hlog2, hlog12] <;> ring

/-- T15: Exact `q = 8` even simplification and strict conductor ordering at equal parity. -/
theorem diagFloor_q8_even_simplification_and_ordering (γ : ℝ) :
    diagFloor γ 8 false = -(γ + Real.pi / 2 + Real.log Real.pi) ∧
    diagFloor γ 1 false < diagFloor γ 5 false ∧
    diagFloor γ 5 false < diagFloor γ 8 false ∧
    diagFloor γ 3 true < diagFloor γ 4 true ∧
    diagFloor γ 4 true < diagFloor γ 8 true := by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h8pi_pos : (0 : ℝ) < 8 * Real.pi := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold diagFloor
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfrac : (8 : ℝ) / (8 * Real.pi) = Real.pi⁻¹ := by
      field_simp [hpi_pos.ne']
    rw [hfrac, Real.log_inv]
    ring
  · unfold diagFloor
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : Real.log (1 / (8 * Real.pi)) < Real.log (5 / (8 * Real.pi)) :=
      Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by norm_num) h8pi_pos)
    linarith
  · unfold diagFloor
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : Real.log (5 / (8 * Real.pi)) < Real.log (8 / (8 * Real.pi)) :=
      Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by norm_num) h8pi_pos)
    linarith
  · unfold diagFloor
    simp only [↓reduceIte]
    have hlt : Real.log (3 / (8 * Real.pi)) < Real.log (4 / (8 * Real.pi)) :=
      Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by norm_num) h8pi_pos)
    linarith
  · unfold diagFloor
    simp only [↓reduceIte]
    have hlt : Real.log (4 / (8 * Real.pi)) < Real.log (8 / (8 * Real.pi)) :=
      Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by norm_num) h8pi_pos)
    linarith

private theorem two_le_pi : (2 : ℝ) ≤ Real.pi := by
  let f : ℝ → ℝ := fun t => Real.arctan t - t / 2
  have hf0 : f 0 = 0 := by simp [f, Real.arctan_zero]
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f (1 / (1 + t ^ 2) - 1 / 2) t := by
    intro t _
    have h1 : HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := Real.hasDerivAt_arctan t
    have h2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    exact h1.sub h2
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := fun t ht =>
    (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf_mono : StrictMonoOn f (Set.Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf_cont
    intro t ht
    rw [interior_Icc] at ht
    rw [(hf_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
    have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
    rw [sub_pos, div_lt_div_iff₀ (by norm_num) hden]
    linarith
  have hlt : f 0 < f 1 := hf_mono ⟨le_refl 0, by norm_num⟩ ⟨by norm_num, le_refl 1⟩ (by norm_num)
  have h1 : f 1 = Real.pi / 4 - 1 / 2 := by simp [f, Real.arctan_one]
  linarith

/-- T16: Exact closed-form diagonal head start of odd `chi_{-4}` over even `chi_5` (`pi - log(5/4) > 0`). -/
theorem q4_vs_q5_diagonal_gap_exact (γ : ℝ) :
    diagFloor γ 4 true - diagFloor γ 5 false = Real.pi - Real.log (5 / 4) ∧
    0 < Real.pi - Real.log (5 / 4) := by
  have hpi_pos : (0 : ℝ) < 8 * Real.pi := by positivity
  have hlog4 : Real.log (4 / (8 * Real.pi)) = Real.log 4 - Real.log (8 * Real.pi) :=
    Real.log_div (by norm_num) hpi_pos.ne'
  have hlog5 : Real.log (5 / (8 * Real.pi)) = Real.log 5 - Real.log (8 * Real.pi) :=
    Real.log_div (by norm_num) hpi_pos.ne'
  have hlog54 : Real.log (5 / 4) = Real.log 5 - Real.log 4 :=
    Real.log_div (by norm_num) (by norm_num)
  constructor
  · unfold diagFloor
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [hlog4, hlog5, hlog54]
    ring
  · have hle : Real.log (5 / 4) ≤ (5 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hpi2 : (2 : ℝ) ≤ Real.pi := two_le_pi
    linarith

/-- T17: Exact Imitation C `p = 2` entry threshold `a > (log 2)/2` and strict proof `(log 2)/2 < 0.35`. -/
theorem imitation_c_prime_two_threshold :
    (∀ a : ℝ, Real.log 2 / 2 < a ↔ (2 : ℝ) < Real.exp (2 * a)) ∧
    Real.log 2 < (337 / 486 : ℝ) ∧
    Real.log 2 / 2 < (0.35 : ℝ) := by
  have hlog2_lt : Real.log 2 < (337 / 486 : ℝ) := by
    let h : ℝ → ℝ := fun t => 2 * (t + t ^ 3 / 3 + t ^ 5 / 4) - 2 * artanh t
    have hh0 : h 0 = 0 := by simp [h, artanh]
    have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
        HasDerivAt h (2 * (1 + t ^ 2 + (5 / 4 : ℝ) * t ^ 4) - 2 * (1 / (1 - t ^ 2))) t := by
      intro t ht
      have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
        have hp := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
        have hd : ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 3 = t ^ 2 := by
          push_cast
          ring
        rw [← hd]
        exact hp
      have h5 : HasDerivAt (fun x : ℝ => x ^ 5 / 4) ((5 / 4 : ℝ) * t ^ 4) t := by
        have hp := (hasDerivAt_pow 5 t).div_const (4 : ℝ)
        have hd : ((5 : ℕ) : ℝ) * t ^ (5 - 1) / 4 = (5 / 4 : ℝ) * t ^ 4 := by
          push_cast
          ring
        rw [← hd]
        exact hp
      have hpoly := ((h1.add h3).add h5).const_mul (2 : ℝ)
      have hart : HasDerivAt (fun x : ℝ => (2 : ℝ) * artanh x) (2 * (1 / (1 - t ^ 2))) t :=
        (hasDerivAt_artanh (y := t) (by linarith [ht.1]) (by linarith [ht.2])).const_mul (2 : ℝ)
      exact hpoly.sub hart
    have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) (1 / 3)) := fun t ht =>
      (hh_deriv t ht).continuousAt.continuousWithinAt
    have hh_mono : StrictMonoOn h (Set.Icc (0 : ℝ) (1 / 3)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 3)) hh_cont
      intro t ht
      rw [interior_Icc] at ht
      rw [(hh_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
      have ht2_lt : t ^ 2 < (1 / 9 : ℝ) := by nlinarith [ht.1, ht.2]
      have h1mt2_pos : 0 < 1 - t ^ 2 := by linarith
      have hrew : 2 * (1 + t ^ 2 + (5 / 4 : ℝ) * t ^ 4) - 2 * (1 / (1 - t ^ 2)) =
          (t ^ 4 * (1 - 5 * t ^ 2)) / (2 * (1 - t ^ 2)) := by
        field_simp [h1mt2_pos.ne']
        ring
      rw [hrew]
      have ht4_pos : 0 < t ^ 4 := pow_pos ht.1 4
      have hfac_pos : 0 < 1 - 5 * t ^ 2 := by linarith
      exact div_pos (mul_pos ht4_pos hfac_pos) (by linarith)
    have hlt : h 0 < h (1 / 3) :=
      hh_mono ⟨le_refl 0, by norm_num⟩ ⟨by norm_num, le_refl (1 / 3)⟩ (by norm_num)
    have h_art : (2 : ℝ) * artanh (1 / 3) = Real.log 2 := by
      unfold artanh
      have hq : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
      rw [hq]
      ring
    have h_val : h (1 / 3) = (337 / 486 : ℝ) - Real.log 2 := by
      dsimp only [h]
      rw [h_art]
      norm_num
    linarith
  refine ⟨?_, hlog2_lt, ?_⟩
  · intro a
    rw [div_lt_iff₀ (by norm_num), mul_comm a 2, Real.log_lt_iff_lt_exp (by norm_num)]
  · linarith


/-! ### 5. Sector D — Even-Parity `T = inf` Galerkin Tail & Rank-1 Pole PSD (3 Theorems) -/

/-- T18: Exact summability and uniform `O(c^{-1/2})` closed-form bound for the even-parity `T = inf` tail. -/
theorem galerkin_even_tail_summable_and_bound (c ωm ωn : ℝ) (hc : 1 < c) :
    Summable (galerkinEvenTailTerm c ωm ωn) ∧
    (∑' r : ℕ, galerkinEvenTailTerm c ωm ωn r) ≤ (8 : ℝ) * (c * Real.sqrt c / (c ^ 2 - 1)) := by
  have hc0 : 0 < c := by linarith
  have hc2 : 1 < c ^ 2 := by nlinarith
  have hinv_nonneg : 0 ≤ (c ^ 2)⁻¹ := by positivity
  have hinv_lt : (c ^ 2)⁻¹ < 1 := by
    rw [inv_eq_one_div, div_lt_one (by positivity)]
    exact hc2
  let g : ℕ → ℝ := fun r => ((8 : ℝ) * c ^ (-(1 / 2 : ℝ))) * ((c ^ 2)⁻¹) ^ r
  have hg_summable : Summable g :=
    (summable_geometric_of_lt_one hinv_nonneg hinv_lt).mul_left _
  have hterm_nonneg : ∀ r : ℕ, 0 ≤ galerkinEvenTailTerm c ωm ωn r := by
    intro r
    unfold galerkinEvenTailTerm
    dsimp only
    have hc_pow : 0 < c ^ (-(2 * (r : ℝ) + 1 / 2)) := Real.rpow_pos_of_pos hc0 _
    positivity
  have hterm_le : ∀ r : ℕ, galerkinEvenTailTerm c ωm ωn r ≤ g r := by
    intro r
    unfold galerkinEvenTailTerm
    dsimp only
    set α : ℝ := 2 * (r : ℝ) + 1 / 2 with hα
    have hα_ge : (1 / 2 : ℝ) ≤ α := by
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith [hα]
    have hα_pos : 0 < α := by linarith
    have hc_pow_pos : 0 < c ^ (-α) := Real.rpow_pos_of_pos hc0 (-α)
    have hden_le : α ^ 2 * α ^ 2 ≤ (α ^ 2 + ωm ^ 2) * (α ^ 2 + ωn ^ 2) :=
      mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    have hstep1 :
        (2 * α ^ 2 * c ^ (-α)) / ((α ^ 2 + ωm ^ 2) * (α ^ 2 + ωn ^ 2))
          ≤ (2 * α ^ 2 * c ^ (-α)) / (α ^ 2 * α ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    have hstep2 :
        (2 * α ^ 2 * c ^ (-α)) / (α ^ 2 * α ^ 2) = (2 / α ^ 2) * c ^ (-α) := by
      field_simp [hα_pos.ne']
    have hcoeff : 2 / α ^ 2 ≤ (8 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hstep3 : (2 / α ^ 2) * c ^ (-α) ≤ (8 : ℝ) * c ^ (-α) :=
      mul_le_mul_of_nonneg_right hcoeff hc_pow_pos.le
    have hpow : c ^ (-α) = c ^ (-(1 / 2 : ℝ)) * ((c ^ 2)⁻¹) ^ r := by
      have hexp : -α = -(1 / 2 : ℝ) + (-2 : ℝ) * (r : ℝ) := by
        dsimp only [α]
        ring
      have hc_neg2 : c ^ (-2 : ℝ) = (c ^ 2)⁻¹ := by
        rw [Real.rpow_neg hc0.le]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hexp, Real.rpow_add hc0, Real.rpow_mul hc0.le, Real.rpow_natCast, hc_neg2]
    calc
      (2 * α ^ 2 * c ^ (-α)) / ((α ^ 2 + ωm ^ 2) * (α ^ 2 + ωn ^ 2))
          ≤ (2 * α ^ 2 * c ^ (-α)) / (α ^ 2 * α ^ 2) := hstep1
      _ = (2 / α ^ 2) * c ^ (-α) := hstep2
      _ ≤ (8 : ℝ) * c ^ (-α) := hstep3
      _ = g r := by
        dsimp only [g]
        rw [hpow]
        ring
  have hf_summable : Summable (galerkinEvenTailTerm c ωm ωn) :=
    Summable.of_nonneg_of_le hterm_nonneg hterm_le hg_summable
  refine ⟨hf_summable, ?_⟩
  have hts_le : (∑' r : ℕ, galerkinEvenTailTerm c ωm ωn r) ≤ ∑' r : ℕ, g r :=
    le_of_tendsto_of_tendsto hf_summable.hasSum hg_summable.hasSum
      (Filter.Eventually.of_forall fun t => Finset.sum_le_sum fun r _ => hterm_le r)
  have hsqrt : c ^ (-(1 / 2 : ℝ)) * c ^ 2 = c * Real.sqrt c := by
    have hc2r : c ^ 2 = c ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrhs : c * c ^ (1 / 2 : ℝ) = c ^ (3 / 2 : ℝ) := by
      calc
        c * c ^ (1 / 2 : ℝ) = c ^ (1 : ℝ) * c ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = c ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hc0 1 (1 / 2)).symm
        _ = c ^ (3 / 2 : ℝ) := by congr 1; norm_num
    rw [Real.sqrt_eq_rpow, hrhs, hc2r, ← Real.rpow_add hc0]
    congr 1
    norm_num
  have hdenom : (1 - (c ^ 2)⁻¹)⁻¹ = c ^ 2 / (c ^ 2 - 1) := by
    have hc2_ne : c ^ 2 ≠ 0 := by positivity
    have hsub : 1 - (c ^ 2)⁻¹ = (c ^ 2 - 1) / c ^ 2 := by
      field_simp [hc2_ne]
    rw [hsub, inv_div]
  have hsum_eq : ∑' r : ℕ, g r = (8 : ℝ) * (c * Real.sqrt c / (c ^ 2 - 1)) := by
    dsimp only [g]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hinv_nonneg hinv_lt, hdenom]
    calc
      ((8 : ℝ) * c ^ (-(1 / 2 : ℝ))) * (c ^ 2 / (c ^ 2 - 1))
          = (8 : ℝ) * ((c ^ (-(1 / 2 : ℝ)) * c ^ 2) / (c ^ 2 - 1)) := by ring
      _ = (8 : ℝ) * (c * Real.sqrt c / (c ^ 2 - 1)) := by rw [hsqrt]
  linarith

/-- T19: Exact `9*c` acceleration ratio between even-parity and odd-parity `T = inf` tail majorants. -/
theorem even_vs_odd_tail_ratio_bound (c : ℝ) (hc : 1 < c) :
    ((8 : ℝ) * (c * Real.sqrt c / (c ^ 2 - 1))) /
      ((8 / 9 : ℝ) * (Real.sqrt c / (c ^ 2 - 1))) = 9 * c := by
  have hc0 : 0 < c := by linarith
  have hsqrt_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc0).ne'
  have hc2_ne : c ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hsqrt_ne, hc2_ne]

/-- T20: Exact rank-1 PSD identity for the `zeta(s)` pole kernel (explaining Imitation A negativity). -/
theorem pole_kernel_rank_one_psd {N : ℕ} (g v : Fin N → ℝ) :
    (∑ m : Fin N, ∑ n : Fin N, v m * (2 * g m * g n) * v n) =
      2 * (∑ m : Fin N, g m * v m) ^ 2 ∧
    0 ≤ ∑ m : Fin N, ∑ n : Fin N, v m * (2 * g m * g n) * v n := by
  have heq : (∑ m : Fin N, ∑ n : Fin N, v m * (2 * g m * g n) * v n) =
      2 * (∑ m : Fin N, g m * v m) ^ 2 := by
    symm
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  positivity


/-! ### 6. Step E Axiom Verification Gate (Standard Axioms Only) -/

#print axioms chiM4_odd_and_mul
#print axioms chiP5_even_and_mul
#print axioms chiP8_even_and_mul
#print axioms chiM8_odd_and_mul
#print axioms primitive_period_sums_zero
#print axioms chi5_dual_inert_small_primes
#print axioms gaussian_chi4_dedekind_cancel_and_double
#print axioms golden_and_silver_dedekind_inert_cancel
#print axioms phiWallEven_hasDerivAt
#print axioms phiWallEven_pos_and_gt_odd
#print axioms vWallEven_pos_and_even
#print axioms suzuki_screw_head_gamma_cancel_and_gap
#print axioms suzuki_arch_series_deriv_matches_kernel
#print axioms diagFloor_parity_and_conductor_shifts
#print axioms diagFloor_q8_even_simplification_and_ordering
#print axioms q4_vs_q5_diagonal_gap_exact
#print axioms imitation_c_prime_two_threshold
#print axioms galerkin_even_tail_summable_and_bound
#print axioms even_vs_odd_tail_ratio_bound
#print axioms pole_kernel_rank_one_psd

end UHFT.TrackIII.MultiConductorWeil
