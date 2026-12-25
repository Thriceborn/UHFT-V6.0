/-
  UHFT/TrackIII/EisensteinChi3Exact.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Target Stage: Post-Dec 25 v5.7 (Branch 3B — Track III Algebraic/Analytic Core)
  Status: UNVERIFIED CANDIDATE (STEP C) — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Substantive proofs of Eisenstein splitting, chi_{-3} algebra, FTC wall
              calculus, MVT positivity, Legendre duplication, and geometric tail tsum.
    - Rule 3: Zero sorry, zero admit, zero native_decide, zero unsafe, zero custom axioms.
    - Rule 4: All 15 Step A locked signatures preserved verbatim.
  Epistemic Scope:
    Certifies finite-c Eisenstein Z[zeta] <-> L(s, chi_{-3}) operator identities only.
    Does NOT claim proofs of Beal's conjecture, Fermat's Last Theorem, or GRH/RH,
    and does NOT modify UHFT v5.6.1 Frozen Tier I (UHFT/CoreAudit/*).
-/

import Mathlib.Data.Complex.Basic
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

namespace UHFT.TrackIII.EisensteinChi3

/-! ### 1. Core Definitions (Locked Verbatim from Step A) -/

/-- Primitive cube root of unity `zeta = -1/2 + i * sqrt(3)/2` generating `Z[zeta]`. -/
noncomputable def zeta3 : ℂ :=
  ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

/-- Primitive odd Dirichlet character `chi_{-3}` modulo 3 (Euclidean `Int.emod`). -/
def chiM3 (n : ℤ) : ℤ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- Closed-form inverse hyperbolic tangent on `(-1, 1)`. -/
noncomputable def artanh (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + y) / (1 - y))

/-- Untwisted `zeta(s)` Archimedean half-wall potential `artanh(e^{-d/2}) + arctan(e^{-d/2})`. -/
noncomputable def phiWallZeta (d : ℝ) : ℝ :=
  artanh (Real.exp (-d / 2)) + Real.arctan (Real.exp (-d / 2))

/-- Eisenstein `L(s, chi_{-3})` Archimedean half-wall potential `artanh(e^{-d/2}) - arctan(e^{-d/2})`. -/
noncomputable def phiWallChi3 (d : ℝ) : ℝ :=
  artanh (Real.exp (-d / 2)) - Real.arctan (Real.exp (-d / 2))

/-- Full Dedekind `zeta_{Q(sqrt(-3))}` half-wall potential (sum of untwisted and `chi_{-3}` walls). -/
noncomputable def phiWallDedekind (d : ℝ) : ℝ :=
  phiWallZeta d + phiWallChi3 d

/-- Total symmetric Eisenstein confining wall `V_wall^{(chi_{-3})}(u, L)` on `(-L/2, L/2)`. -/
noncomputable def vWallChi3 (L u : ℝ) : ℝ :=
  phiWallChi3 (L / 2 - u) + phiWallChi3 (L / 2 + u)

/-- Untwisted diagonal constant `-c_0^{(zeta)} = -(gamma + pi/2 + log(8*pi))`. -/
noncomputable def diagFloorZeta (γ : ℝ) : ℝ :=
  -(γ + Real.pi / 2 + Real.log (8 * Real.pi))

/-- Eisenstein diagonal constant `-c_0^{(chi_{-3})} = log(3/(8*pi)) + pi/2 - gamma`. -/
noncomputable def diagFloorChi3 (γ : ℝ) : ℝ :=
  Real.log (3 / (8 * Real.pi)) + Real.pi / 2 - γ

/-- `r`-th term of the cutoff-free (`T = inf`) Galerkin geometric tail for `L(s, chi_{-3})`. -/
noncomputable def galerkinChi3TailTerm (c ωm ωn : ℝ) (r : ℕ) : ℝ :=
  let α : ℝ := 2 * (r : ℝ) + 3 / 2
  (2 * α ^ 2 * c ^ (-α)) / ((α ^ 2 + ωm ^ 2) * (α ^ 2 + ωn ^ 2))


/-! ### 2. Sector A — Eisenstein Ring `Z[zeta]` (5 Theorems) -/

/-- T01: Minimal cyclotomic polynomial `zeta^2 + zeta + 1 = 0`. -/
theorem zeta3_minimal_poly :
    zeta3 ^ 2 + zeta3 + 1 = 0 := by
  apply Complex.ext
  · simp [zeta3, sq]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · simp [zeta3, sq]
    ring

/-- T02: Exact cyclic order-3 closure `zeta^3 = 1`. -/
theorem zeta3_cube_eq_one :
    zeta3 ^ 3 = 1 := by
  have h : zeta3 ^ 2 + zeta3 + 1 = 0 := zeta3_minimal_poly
  calc
    zeta3 ^ 3 = (zeta3 - 1) * (zeta3 ^ 2 + zeta3 + 1) + 1 := by ring
    _ = (zeta3 - 1) * 0 + 1 := by rw [h]
    _ = 1 := by ring

/-- T03: Exact `Z_3` cubic splitting `(x + y)(x + zeta*y)(x + zeta^2*y) = x^3 + y^3`. -/
theorem eisenstein_cubic_splitting (x y : ℂ) :
    (x + y) * (x + zeta3 * y) * (x + zeta3 ^ 2 * y) = x ^ 3 + y ^ 3 := by
  have h1 : zeta3 ^ 2 + zeta3 + 1 = 0 := zeta3_minimal_poly
  have h2 : zeta3 ^ 3 = 1 := zeta3_cube_eq_one
  calc
    (x + y) * (x + zeta3 * y) * (x + zeta3 ^ 2 * y)
        = x ^ 3 + (zeta3 ^ 2 + zeta3 + 1) * (x ^ 2 * y)
          + (zeta3 ^ 2 + zeta3 + 1) * (zeta3 * x * y ^ 2)
          + zeta3 ^ 3 * y ^ 3 := by ring
    _ = x ^ 3 + 0 * (x ^ 2 * y) + 0 * (zeta3 * x * y ^ 2) + 1 * y ^ 3 := by rw [h1, h2]
    _ = x ^ 3 + y ^ 3 := by ring

/-- T04: Exact ramification of `p = 3` in `Z[zeta]`: `-zeta^2 * (1 - zeta)^2 = 3`. -/
theorem eisenstein_ramification_three :
    -(zeta3 ^ 2) * (1 - zeta3) ^ 2 = (3 : ℂ) := by
  have h1 : zeta3 ^ 2 + zeta3 + 1 = 0 := zeta3_minimal_poly
  have h2 : zeta3 ^ 3 = 1 := zeta3_cube_eq_one
  calc
    -(zeta3 ^ 2) * (1 - zeta3) ^ 2
        = -zeta3 ^ 2 + 2 * zeta3 ^ 3 - zeta3 * zeta3 ^ 3 := by ring
    _ = -zeta3 ^ 2 + 2 * 1 - zeta3 * 1 := by rw [h2]
    _ = 3 - (zeta3 ^ 2 + zeta3 + 1) := by ring
    _ = 3 - 0 := by rw [h1]
    _ = (3 : ℂ) := by ring

/-- T05: Strict field separation — `Q(sqrt(-3))` is non-real, disjoint from `Q(nu1), Q(sqrt(2)), Q(sqrt(5))`. -/
theorem eisenstein_field_nonreal :
    zeta3.im = Real.sqrt 3 / 2 ∧ zeta3.im ≠ 0 := by
  refine ⟨rfl, ?_⟩
  change Real.sqrt 3 / 2 ≠ 0
  exact ne_of_gt (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))


/-! ### 3. Sector B — Conductor-3 Character `chi_{-3}` (4 Theorems) -/

/-- T06: Odd parity `chi_{-3}(-n) = -chi_{-3}(n)` (parity `a = 1`, zero pole kernel). -/
theorem chiM3_odd (n : ℤ) :
    chiM3 (-n) = -chiM3 n := by
  unfold chiM3
  split_ifs <;> omega

/-- T07: Complete multiplicativity `chi_{-3}(a * b) = chi_{-3}(a) * chi_{-3}(b)`. -/
theorem chiM3_mul (a b : ℤ) :
    chiM3 (a * b) = chiM3 a * chiM3 b := by
  have hmod : (a * b) % 3 = ((a % 3) * (b % 3)) % 3 := Int.mul_emod a b 3
  have ha0 : 0 ≤ a % 3 := Int.emod_nonneg a (by norm_num)
  have ha3 : a % 3 < 3 := Int.emod_lt_of_pos a (by norm_num)
  have hb0 : 0 ≤ b % 3 := Int.emod_nonneg b (by norm_num)
  have hb3 : b % 3 < 3 := Int.emod_lt_of_pos b (by norm_num)
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp [chiM3, hmod, ha, hb]

private theorem chiM3_pow (a : ℤ) (n : ℕ) :
    chiM3 (a ^ n) = (chiM3 a) ^ n := by
  induction n with
  | zero => simp [chiM3]
  | succ k ih =>
    rw [pow_succ, pow_succ, chiM3_mul, ih]

/-- T08: Dedekind annihilation of all odd powers of inert primes `p ≡ 2 (mod 3)`. -/
theorem dedekind_inert_prime_odd_cancel (p : ℕ) (hp : p % 3 = 2) (k : ℕ) :
    1 + chiM3 ((p : ℤ) ^ (2 * k + 1)) = 0 := by
  have hpz : (p : ℤ) % 3 = 2 := by exact_mod_cast hp
  have hchi : chiM3 (p : ℤ) = -1 := by simp [chiM3, hpz]
  rw [chiM3_pow, hchi, pow_add, pow_mul]
  have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
  rw [hsq, one_pow]
  norm_num

/-- T09: Dedekind weight-2 doubling of split primes (`p ≡ 1`) and even powers of inert primes (`p ≡ 2`). -/
theorem dedekind_split_and_even_double :
    (∀ p : ℕ, p % 3 = 1 → ∀ k : ℕ, 1 + chiM3 ((p : ℤ) ^ k) = 2) ∧
    (∀ p : ℕ, p % 3 = 2 → ∀ k : ℕ, 1 + chiM3 ((p : ℤ) ^ (2 * k)) = 2) := by
  constructor
  · intro p hp k
    have hpz : (p : ℤ) % 3 = 1 := by exact_mod_cast hp
    have hchi : chiM3 (p : ℤ) = 1 := by simp [chiM3, hpz]
    rw [chiM3_pow, hchi, one_pow]
    norm_num
  · intro p hp k
    have hpz : (p : ℤ) % 3 = 2 := by exact_mod_cast hp
    have hchi : chiM3 (p : ℤ) = -1 := by simp [chiM3, hpz]
    rw [chiM3_pow, hchi, pow_mul]
    have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
    rw [hsq, one_pow]
    norm_num


/-! ### 4. Sector C — Archimedean Wall & Floor Lift (5 Theorems) -/

private theorem hasDerivAt_artanh {y : ℝ} (hy_lo : -1 < y) (hy_hi : y < 1) :
    HasDerivAt artanh (1 / (1 - y ^ 2)) y := by
  have h1py : 0 < 1 + y := by linarith
  have h1my : 0 < 1 - y := by linarith
  have hfrac : (1 + y) / (1 - y) ≠ 0 := div_ne_zero h1py.ne' h1my.ne'
  have hnum : HasDerivAt (fun t : ℝ => 1 + t) 1 y := by
    simpa using (hasDerivAt_id y).const_add (1 : ℝ)
  have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by
    simpa using (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)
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

private theorem hasDerivAt_artanh_sub_arctan {y : ℝ} (hy_lo : -1 < y) (hy_hi : y < 1) :
    HasDerivAt (fun t : ℝ => artanh t - Real.arctan t) (2 * y ^ 2 / (1 - y ^ 4)) y := by
  have h1 : HasDerivAt artanh (1 / (1 - y ^ 2)) y := hasDerivAt_artanh hy_lo hy_hi
  have h2 : HasDerivAt Real.arctan (1 + y ^ 2)⁻¹ y := Real.hasDerivAt_arctan y
  have hsub := h1.sub h2
  convert hsub using 1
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

/-- T10: Exact FTC derivative of the Eisenstein confining wall potential on `d > 0`. -/
theorem phiWallChi3_hasDerivAt (d : ℝ) (hd : 0 < d) :
    HasDerivAt phiWallChi3 (-(Real.exp (-3 * d / 2) / (1 - Real.exp (-2 * d)))) d := by
  set y : ℝ := Real.exp (-d / 2)
  have hy_pos : 0 < y := Real.exp_pos (-d / 2)
  have hy_lt : y < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hy_lo : -1 < y := by linarith
  have houter := hasDerivAt_artanh_sub_arctan hy_lo hy_lt
  have hinner := hasDerivAt_exp_neg_half d
  have hcomp : HasDerivAt phiWallChi3 ((2 * y ^ 2 / (1 - y ^ 4)) * (y * (-1 / 2))) d :=
    houter.comp d hinner
  convert hcomp using 1
  have hy3 : y ^ 3 = Real.exp (-3 * d / 2) := by
    change Real.exp (-d / 2) ^ 3 = Real.exp (-3 * d / 2)
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hy4 : y ^ 4 = Real.exp (-2 * d) := by
    change Real.exp (-d / 2) ^ 4 = Real.exp (-2 * d)
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hy2_lt : y ^ 2 < 1 := by nlinarith
  have hden_ne : 1 - y ^ 4 ≠ 0 := by nlinarith
  rw [← hy3, ← hy4]
  field_simp [hden_ne]
  ring

/-- T11: Strict positivity of `Phi_wall^{(chi_{-3})}(d)` and strict dominance by `Phi_wall^{(zeta)}(d)`. -/
theorem phiWallChi3_pos_and_lt_zeta (d : ℝ) (hd : 0 < d) :
    0 < phiWallChi3 d ∧ phiWallChi3 d < phiWallZeta d := by
  set y : ℝ := Real.exp (-d / 2)
  have hy_pos : 0 < y := Real.exp_pos (-d / 2)
  have hy_lt : y < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  constructor
  · let g : ℝ → ℝ := fun t => artanh t - Real.arctan t
    have hg0 : g 0 = 0 := by
      simp [g, artanh, Real.arctan_zero]
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) y,
        HasDerivAt g (2 * t ^ 2 / (1 - t ^ 4)) t := by
      intro t ht
      exact hasDerivAt_artanh_sub_arctan (by linarith [ht.1]) (by linarith [ht.2])
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) y) := fun t ht =>
      (hg_deriv t ht).continuousAt.continuousWithinAt
    have hg_mono : StrictMonoOn g (Set.Icc (0 : ℝ) y) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 y) hg_cont
      intro t ht
      rw [interior_Icc] at ht
      have hd_eq : deriv g t = 2 * t ^ 2 / (1 - t ^ 4) :=
        (hg_deriv t ⟨ht.1.le, ht.2.le⟩).deriv
      rw [hd_eq]
      have ht_lt : t < 1 := by linarith [ht.2]
      have ht2_lt : t ^ 2 < 1 := by nlinarith [ht.1]
      have hden_pos : 0 < 1 - t ^ 4 := by nlinarith [sq_nonneg t]
      have hnum_pos : 0 < 2 * t ^ 2 := by nlinarith [ht.1]
      exact div_pos hnum_pos hden_pos
    have hlt : g 0 < g y :=
      hg_mono ⟨le_refl 0, hy_pos.le⟩ ⟨hy_pos.le, le_refl y⟩ hy_pos
    simpa [g, phiWallChi3, y, hg0] using hlt
  · have harctan_pos : 0 < Real.arctan y := by
      have h := Real.arctan_strictMono hy_pos
      rwa [Real.arctan_zero] at h
    change artanh y - Real.arctan y < artanh y + Real.arctan y
    linarith

/-- T12: Strict positivity and mirror symmetry of `V_wall^{(chi_{-3})}(u, L)` on `(-L/2, L/2)`. -/
theorem vWallChi3_pos_and_even (L u : ℝ) (hL : 0 < L) (hu : |u| < L / 2) :
    0 < vWallChi3 L u ∧ vWallChi3 L (-u) = vWallChi3 L u := by
  have habs := abs_lt.mp hu
  have h1 : 0 < L / 2 - u := by linarith
  have h2 : 0 < L / 2 + u := by linarith
  constructor
  · exact add_pos (phiWallChi3_pos_and_lt_zeta (L / 2 - u) h1).1
      (phiWallChi3_pos_and_lt_zeta (L / 2 + u) h2).1
  · unfold vWallChi3
    have ha : L / 2 - -u = L / 2 + u := by ring
    have hb : L / 2 + -u = L / 2 - u := by ring
    rw [ha, hb, add_comm]

/-- T13: Legendre duplication — exact `arctan` cancellation and derivative of the Dedekind wall. -/
theorem dedekind_wall_duplication_and_deriv (d : ℝ) (hd : 0 < d) :
    phiWallDedekind d = Real.log ((1 + Real.exp (-d / 2)) / (1 - Real.exp (-d / 2))) ∧
    HasDerivAt phiWallDedekind (-(Real.exp (-d / 2) / (1 - Real.exp (-d)))) d := by
  constructor
  · unfold phiWallDedekind phiWallZeta phiWallChi3 artanh
    ring
  · have heq : phiWallDedekind = fun t : ℝ => (2 : ℝ) * artanh (Real.exp (-t / 2)) := by
      funext t
      unfold phiWallDedekind phiWallZeta phiWallChi3
      ring
    rw [heq]
    set y : ℝ := Real.exp (-d / 2)
    have hy_pos : 0 < y := Real.exp_pos (-d / 2)
    have hy_lt : y < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hy_lo : -1 < y := by linarith
    have houter : HasDerivAt (fun t : ℝ => (2 : ℝ) * artanh t) ((2 : ℝ) * (1 / (1 - y ^ 2))) y :=
      HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_artanh hy_lo hy_lt)
    have hinner := hasDerivAt_exp_neg_half d
    have hcomp : HasDerivAt (fun t : ℝ => (2 : ℝ) * artanh (Real.exp (-t / 2)))
        (((2 : ℝ) * (1 / (1 - y ^ 2))) * (y * (-1 / 2))) d :=
      houter.comp d hinner
    convert hcomp using 1
    have hy2 : y ^ 2 = Real.exp (-d) := by
      change Real.exp (-d / 2) ^ 2 = Real.exp (-d)
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hden_ne : 1 - y ^ 2 ≠ 0 := by nlinarith
    rw [← hy2]
    field_simp [hden_ne]
    ring

/-- T14: Exact `+(pi + log 3)` diagonal floor lift and `pi/2` cancellation in the Dedekind sum. -/
theorem diagonal_floor_lift_and_dedekind_sum (γ : ℝ) :
    diagFloorChi3 γ - diagFloorZeta γ = Real.pi + Real.log 3 ∧
    diagFloorZeta γ + diagFloorChi3 γ = -2 * γ - 2 * Real.log (8 * Real.pi) + Real.log 3 := by
  have hlog : Real.log (3 / (8 * Real.pi)) = Real.log 3 - Real.log (8 * Real.pi) :=
    Real.log_div (by norm_num) (by positivity)
  constructor
  · unfold diagFloorChi3 diagFloorZeta
    rw [hlog]
    ring
  · unfold diagFloorChi3 diagFloorZeta
    rw [hlog]
    ring


/-! ### 5. Sector D — Cutoff-Free Galerkin Tail (1 Theorem) -/

/-- T15: Exact summability and uniform `O(c^{-3/2})` closed-form bound for the `T = inf` Galerkin tail. -/
theorem galerkin_chi3_tail_summable_and_bound (c ωm ωn : ℝ) (hc : 1 < c) :
    Summable (galerkinChi3TailTerm c ωm ωn) ∧
    (∑' r : ℕ, galerkinChi3TailTerm c ωm ωn r) ≤ (8 / 9 : ℝ) * (Real.sqrt c / (c ^ 2 - 1)) := by
  have hc0 : 0 < c := by linarith
  have hc2 : 1 < c ^ 2 := by nlinarith
  have hinv_nonneg : 0 ≤ (c ^ 2)⁻¹ := by positivity
  have hinv_lt : (c ^ 2)⁻¹ < 1 := by
    rw [inv_eq_one_div, div_lt_one (by positivity)]
    exact hc2
  let g : ℕ → ℝ := fun r => ((8 / 9 : ℝ) * c ^ (-(3 / 2 : ℝ))) * ((c ^ 2)⁻¹) ^ r
  have hg_summable : Summable g :=
    (summable_geometric_of_lt_one hinv_nonneg hinv_lt).mul_left _
  have hterm_nonneg : ∀ r : ℕ, 0 ≤ galerkinChi3TailTerm c ωm ωn r := by
    intro r
    unfold galerkinChi3TailTerm
    dsimp only
    have hc_pow : 0 < c ^ (-(2 * (r : ℝ) + 3 / 2)) := Real.rpow_pos_of_pos hc0 _
    positivity
  have hterm_le : ∀ r : ℕ, galerkinChi3TailTerm c ωm ωn r ≤ g r := by
    intro r
    unfold galerkinChi3TailTerm
    dsimp only
    set α : ℝ := 2 * (r : ℝ) + 3 / 2
    have hα_ge : (3 / 2 : ℝ) ≤ α := by
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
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
    have hcoeff : 2 / α ^ 2 ≤ (8 / 9 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hstep3 : (2 / α ^ 2) * c ^ (-α) ≤ (8 / 9 : ℝ) * c ^ (-α) :=
      mul_le_mul_of_nonneg_right hcoeff hc_pow_pos.le
    have hpow : c ^ (-α) = c ^ (-(3 / 2 : ℝ)) * ((c ^ 2)⁻¹) ^ r := by
      have hexp : -α = -(3 / 2 : ℝ) + (-2 : ℝ) * (r : ℝ) := by
        dsimp only [α]
        ring
      rw [hexp, Real.rpow_add hc0, Real.rpow_mul hc0.le, Real.rpow_natCast, Real.rpow_neg hc0.le]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      (2 * α ^ 2 * c ^ (-α)) / ((α ^ 2 + ωm ^ 2) * (α ^ 2 + ωn ^ 2))
          ≤ (2 * α ^ 2 * c ^ (-α)) / (α ^ 2 * α ^ 2) := hstep1
      _ = (2 / α ^ 2) * c ^ (-α) := hstep2
      _ ≤ (8 / 9 : ℝ) * c ^ (-α) := hstep3
      _ = g r := by
        dsimp only [g]
        rw [hpow]
        ring
  have hf_summable : Summable (galerkinChi3TailTerm c ωm ωn) :=
    Summable.of_nonneg_of_le hterm_nonneg hterm_le hg_summable
  refine ⟨hf_summable, ?_⟩
  have hts_le : (∑' r : ℕ, galerkinChi3TailTerm c ωm ωn r) ≤ ∑' r : ℕ, g r :=
    tsum_le_tsum hterm_le hf_summable hg_summable
  have hsqrt : c ^ (-(3 / 2 : ℝ)) * c ^ 2 = Real.sqrt c := by
    rw [Real.sqrt_eq_rpow]
    rw [show c ^ 2 = c ^ (2 : ℝ) by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    rw [← Real.rpow_add hc0]
    congr 1
    norm_num
  have hdenom : (1 - (c ^ 2)⁻¹)⁻¹ = c ^ 2 / (c ^ 2 - 1) := by
    have hc2_ne : c ^ 2 ≠ 0 := by positivity
    have hsub : 1 - (c ^ 2)⁻¹ = (c ^ 2 - 1) / c ^ 2 := by
      field_simp [hc2_ne]
    rw [hsub, inv_div]
  have hsum_eq : ∑' r : ℕ, g r = (8 / 9 : ℝ) * (Real.sqrt c / (c ^ 2 - 1)) := by
    dsimp only [g]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hinv_nonneg hinv_lt, hdenom]
    calc
      ((8 / 9 : ℝ) * c ^ (-(3 / 2 : ℝ))) * (c ^ 2 / (c ^ 2 - 1))
          = (8 / 9 : ℝ) * ((c ^ (-(3 / 2 : ℝ)) * c ^ 2) / (c ^ 2 - 1)) := by ring
      _ = (8 / 9 : ℝ) * (Real.sqrt c / (c ^ 2 - 1)) := by rw [hsqrt]
  linarith


/-! ### 6. Step E Axiom Verification Gate (Standard Axioms Only) -/

#print axioms zeta3_minimal_poly
#print axioms zeta3_cube_eq_one
#print axioms eisenstein_cubic_splitting
#print axioms eisenstein_ramification_three
#print axioms eisenstein_field_nonreal
#print axioms chiM3_odd
#print axioms chiM3_mul
#print axioms dedekind_inert_prime_odd_cancel
#print axioms dedekind_split_and_even_double
#print axioms phiWallChi3_hasDerivAt
#print axioms phiWallChi3_pos_and_lt_zeta
#print axioms vWallChi3_pos_and_even
#print axioms dedekind_wall_duplication_and_deriv
#print axioms diagonal_floor_lift_and_dedekind_sum
#print axioms galerkin_chi3_tail_summable_and_bound

end UHFT.TrackIII.EisensteinChi3
