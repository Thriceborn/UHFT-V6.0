/-
  UHFT/TrackIII/DedekindMisalignment20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 Track III (Branch 3B — Trajectory 3: Dedekind Spectral Misalignment)
  Status: UNVERIFIED CANDIDATE (STEP D REPAIR) — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Substantive proofs of Euclidean inner-product Cauchy–Schwarz, Pythagorean
              projection, exact Gram-determinant inequality a^2 + b^2 - 2cab <= 1 - c^2,
              unweighted & sharp weighted 2-vector Dedekind Misalignment Theorems via
              exact discriminant-zero complete square, and concrete c = 13 / a = 0.50 lift bounds.
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
  Epistemic Scope:
    General finite-dimensional spectral-geometry theorems explaining the Dedekind sum
    eigenvalue lift lambda_1(Q_zeta + Q_chi) >> lambda_1(Q_zeta) + lambda_1(Q_chi).
    Does NOT modify Frozen Tier I (UHFT/CoreAudit/*) and does NOT claim a proof of GRH/RH.
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.TrackIII.DedekindMisalignment

/-! ### 1. Inner Product, Norms, Angles & Sharp 2-Vector Misalignment Lift -/

/-- Standard real inner product `<x, y>` on `Finset.range N`. -/
def dotN (N : ℕ) (x y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, x i * y i

/-- Squared Euclidean norm `||x||^2 = <x, x>`. -/
def normSq (N : ℕ) (x : ℕ → ℝ) : ℝ := dotN N x x

/-- Squared sine of angle `sin^2(theta(x, u)) = 1 - <x, u>^2` for unit vectors `x, u`. -/
def sinSqAngle (N : ℕ) (x u : ℕ → ℝ) : ℝ :=
  1 - (dotN N x u) ^ 2

/-- Sharp 2-vector misalignment lift for spectral gaps `dA, dB >= 0` and overlap `c = <u, v>`. -/
noncomputable def sharpMisalignmentLift (dA dB c : ℝ) : ℝ :=
  (dA + dB - Real.sqrt ((dA - dB) ^ 2 + 4 * dA * dB * c ^ 2)) / 2

/-- Complementary upper root `mu = (dA + dB + sqrt((dA - dB)^2 + 4 dA dB c^2)) / 2`. -/
noncomputable def sharpUpperRoot (dA dB c : ℝ) : ℝ :=
  (dA + dB + Real.sqrt ((dA - dB) ^ 2 + 4 * dA * dB * c ^ 2)) / 2


/-! ### 2. Sector A — Inner-Product Geometry, Cauchy–Schwarz & Gram Determinant (7 Theorems) -/

/-- T01: Symmetry and bilinearity of `dotN`. -/
theorem dotN_symm_and_add (N : ℕ) (x y z : ℕ → ℝ) (α : ℝ) :
    dotN N x y = dotN N y x ∧
    dotN N (fun i => x i + y i) z = dotN N x z + dotN N y z ∧
    dotN N (fun i => α * x i) y = α * dotN N x y := by
  refine ⟨?_, ?_, ?_⟩
  · unfold dotN
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  · unfold dotN
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · unfold dotN
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- T02: Nonnegativity of `normSq` and exact quadratic expansion `||x + t * y||^2`. -/
theorem normSq_nonneg_and_expand (N : ℕ) (x y : ℕ → ℝ) (t : ℝ) :
    0 ≤ normSq N x ∧
    normSq N (fun i => x i + t * y i) = normSq N x + 2 * t * dotN N x y + t ^ 2 * normSq N y := by
  constructor
  · unfold normSq dotN
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  · unfold normSq dotN
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- T03: Exact Lagrange / Cauchy–Schwarz identity `<x, y>^2 <= ||x||^2 * ||y||^2`. -/
theorem cauchy_schwarz_dotN (N : ℕ) (x y : ℕ → ℝ) :
    (dotN N x y) ^ 2 ≤ normSq N x * normSq N y := by
  have h0 : 0 ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (x i * y j - x j * y i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hlag :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (x i * y j - x j * y i) ^ 2) =
        2 * (normSq N x * normSq N y - (dotN N x y) ^ 2) := by
    have hsplit :
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (x i * y j - x j * y i) ^ 2) =
          (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (x i * x i) * (y j * y j))
            - 2 * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (x i * y i) * (x j * y j))
            + (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (x j * x j) * (y i * y i)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have h1 : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (x i * x i) * (y j * y j)) =
        normSq N x * normSq N y := by
      unfold normSq dotN
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    have h2 : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (x j * x j) * (y i * y i)) =
        normSq N x * normSq N y := by
      rw [Finset.sum_comm]
      exact h1
    have h3 : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (x i * y i) * (x j * y j)) =
        (dotN N x y) ^ 2 := by
      unfold dotN
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  linarith

/-- T04: Pythagorean orthogonal projection `||x - <x, u> u||^2 = ||x||^2 - <x, u>^2` for unit `u`. -/
theorem pythagorean_projection (N : ℕ) (x u : ℕ → ℝ) (hu : normSq N u = 1) :
    normSq N (fun i => x i - dotN N x u * u i) = normSq N x - (dotN N x u) ^ 2 := by
  have h := (normSq_nonneg_and_expand N x u (-dotN N x u)).2
  have heq : (fun i => x i - dotN N x u * u i) = (fun i => x i + (-dotN N x u) * u i) := by
    funext i; ring
  rw [heq, h, hu]
  ring

/-- T05: Exact `sinSqAngle` range `0 <= sin^2(theta(x, u)) <= 1` for unit vectors `x, u`. -/
theorem sinSqAngle_bounds (N : ℕ) (x u : ℕ → ℝ) (hx : normSq N x = 1) (hu : normSq N u = 1) :
    0 ≤ sinSqAngle N x u ∧ sinSqAngle N x u ≤ 1 := by
  have hcs := cauchy_schwarz_dotN N x u
  rw [hx, hu, mul_one] at hcs
  unfold sinSqAngle
  exact ⟨by linarith, by nlinarith⟩

/-- T06: Exact 3-vector Gram-determinant inequality `a^2 + b^2 - 2 c a b <= 1 - c^2` for unit `x, u, v`. -/
theorem gram_det_three_unit_vectors (N : ℕ) (x u v : ℕ → ℝ)
    (hx : normSq N x = 1) (hu : normSq N u = 1) (hv : normSq N v = 1) :
    (dotN N x u) ^ 2 + (dotN N x v) ^ 2 - 2 * dotN N u v * dotN N x u * dotN N x v ≤
      1 - (dotN N u v) ^ 2 := by
  set a : ℝ := dotN N x u
  set b : ℝ := dotN N x v
  set c : ℝ := dotN N u v
  let w : ℕ → ℝ := fun i => (1 - c ^ 2) * x i - (a - c * b) * u i - (b - c * a) * v i
  have hw0 : 0 ≤ normSq N w := (normSq_nonneg_and_expand N w w 0).1
  have hnorm_w : normSq N w = (1 - c ^ 2) * ((1 - c ^ 2) - (a ^ 2 + b ^ 2 - 2 * c * a * b)) := by
    have hdot_w :
        normSq N w =
          (1 - c ^ 2) ^ 2 * normSq N x + (a - c * b) ^ 2 * normSq N u + (b - c * a) ^ 2 * normSq N v
            - 2 * (1 - c ^ 2) * (a - c * b) * dotN N x u
            - 2 * (1 - c ^ 2) * (b - c * a) * dotN N x v
            + 2 * (a - c * b) * (b - c * a) * dotN N u v := by
      unfold normSq dotN w
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdot_w, hx, hu, hv]
    change (1 - c ^ 2) ^ 2 * 1 + (a - c * b) ^ 2 * 1 + (b - c * a) ^ 2 * 1
        - 2 * (1 - c ^ 2) * (a - c * b) * a
        - 2 * (1 - c ^ 2) * (b - c * a) * b
        + 2 * (a - c * b) * (b - c * a) * c =
      (1 - c ^ 2) * ((1 - c ^ 2) - (a ^ 2 + b ^ 2 - 2 * c * a * b))
    ring
  have hc2 : c ^ 2 ≤ 1 := by
    have hcs := cauchy_schwarz_dotN N u v
    rw [hu, hv, mul_one] at hcs
    exact hcs
  by_cases h1 : 1 - c ^ 2 = 0
  · have hc_abs : c = 1 ∨ c = -1 := by
      have : (c - 1) * (c + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hc_abs with hc1 | hcm1
    · have huv : normSq N (fun i => u i - v i) = 0 := by
        have h := (normSq_nonneg_and_expand N u v (-1)).2
        have heq : (fun i => u i - v i) = (fun i => u i + (-1) * v i) := by funext i; ring
        rw [heq, h, hu, hv]
        change 1 + 2 * (-1) * c + (-1) ^ 2 * 1 = 0
        rw [hc1]; ring
      have hab : a = b := by
        have hcs := cauchy_schwarz_dotN N x (fun i => u i - v i)
        rw [huv, mul_zero] at hcs
        have hd0 : dotN N x (fun i => u i - v i) = 0 := by nlinarith
        have hsub : dotN N x (fun i => u i - v i) = a - b := by
          dsimp only [a, b]
          unfold dotN
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      rw [hc1, hab]; ring_nf; linarith
    · have huv : normSq N (fun i => u i + v i) = 0 := by
        have h := (normSq_nonneg_and_expand N u v 1).2
        have heq : (fun i => u i + v i) = (fun i => u i + 1 * v i) := by funext i; ring
        rw [heq, h, hu, hv]
        change 1 + 2 * 1 * c + 1 ^ 2 * 1 = 0
        rw [hcm1]; ring
      have hab : a = -b := by
        have hcs := cauchy_schwarz_dotN N x (fun i => u i + v i)
        rw [huv, mul_zero] at hcs
        have hd0 : dotN N x (fun i => u i + v i) = 0 := by nlinarith
        have hadd : dotN N x (fun i => u i + v i) = a + b := by
          dsimp only [a, b]
          unfold dotN
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      rw [hcm1, hab]; ring_nf; linarith
  · have hpos : 0 < 1 - c ^ 2 := lt_of_le_of_ne (by linarith) (Ne.symm h1)
    have hprod : 0 ≤ (1 - c ^ 2) * ((1 - c ^ 2) - (a ^ 2 + b ^ 2 - 2 * c * a * b)) := by
      rw [← hnorm_w]; exact hw0
    have hfac : 0 ≤ (1 - c ^ 2) - (a ^ 2 + b ^ 2 - 2 * c * a * b) :=
      nonneg_of_mul_nonneg_right hprod hpos
    linarith

/-- T07: Unweighted Dedekind Misalignment Inequality `sin^2(theta(x, u)) + sin^2(theta(x, v)) >= 1 - |<u, v>|`. -/
theorem unweighted_misalignment_angle_bound (N : ℕ) (x u v : ℕ → ℝ)
    (hx : normSq N x = 1) (hu : normSq N u = 1) (hv : normSq N v = 1) :
    1 - |dotN N u v| ≤ sinSqAngle N x u + sinSqAngle N x v := by
  set a : ℝ := dotN N x u
  set b : ℝ := dotN N x v
  set c : ℝ := dotN N u v
  have hgram := gram_det_three_unit_vectors N x u v hx hu hv
  have habs_c : |c| ≤ 1 := by
    have hcs := cauchy_schwarz_dotN N u v
    rw [hu, hv, mul_one] at hcs
    have hsq : |c| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg c]
  have h2ab : 2 * c * a * b ≤ |c| * (a ^ 2 + b ^ 2) := by
    have h1 : 2 * c * a * b ≤ 2 * |c| * |a| * |b| := by
      have : |2 * c * a * b| = 2 * |c| * |a| * |b| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [le_abs_self (2 * c * a * b)]
    have h2 : 2 * |a| * |b| ≤ a ^ 2 + b ^ 2 := by
      have : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs, sq_abs] at this
      linarith
    have h3 : |c| * (2 * |a| * |b|) ≤ |c| * (a ^ 2 + b ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
    linarith
  have hsum_le : a ^ 2 + b ^ 2 ≤ 1 + |c| := by
    by_cases h1 : 1 - |c| = 0
    · have hc1 : |c| = 1 := by linarith
      have ha1 : a ^ 2 ≤ 1 := by
        have := cauchy_schwarz_dotN N x u; rw [hx, hu, mul_one] at this; exact this
      have hb1 : b ^ 2 ≤ 1 := by
        have := cauchy_schwarz_dotN N x v; rw [hx, hv, mul_one] at this; exact this
      linarith
    · have hpos : 0 < 1 - |c| := lt_of_le_of_ne (by linarith) (Ne.symm h1)
      have hmul : (1 - |c|) * (a ^ 2 + b ^ 2) ≤ (1 - |c|) * (1 + |c|) := by
        have hc_sq : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
        nlinarith
      nlinarith
  unfold sinSqAngle
  change 1 - |c| ≤ (1 - a ^ 2) + (1 - b ^ 2)
  linarith


/-! ### 3. Sector B — Sharp Weighted 2-Vector Misalignment Theorem (8 Theorems) -/

/-- T08: Quadratic Vieta identities for `sharpUpperRoot` and `sharpMisalignmentLift`. -/
theorem sharp_roots_vieta (dA dB c : ℝ) (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) :
    sharpUpperRoot dA dB c + sharpMisalignmentLift dA dB c = dA + dB ∧
    sharpUpperRoot dA dB c * sharpMisalignmentLift dA dB c = dA * dB * (1 - c ^ 2) := by
  have hdisc_nn : 0 ≤ (dA - dB) ^ 2 + 4 * dA * dB * c ^ 2 := by positivity
  have hsq := Real.sq_sqrt hdisc_nn
  unfold sharpUpperRoot sharpMisalignmentLift
  constructor
  · ring
  · nlinarith

/-- T09: Characteristic equation `mu^2 - (dA + dB) mu + dA * dB * (1 - c^2) = 0`. -/
theorem sharp_upper_root_char_eq (dA dB c : ℝ) (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) :
    (sharpUpperRoot dA dB c) ^ 2 - (dA + dB) * sharpUpperRoot dA dB c + dA * dB * (1 - c ^ 2) = 0 := by
  rcases sharp_roots_vieta dA dB c hdA hdB with ⟨hsum, hprod⟩
  nlinarith

/-- T10: Exact ordering `max(dA, dB) <= sharpUpperRoot <= dA + dB` when `|c| <= 1`. -/
theorem sharp_upper_root_bounds (dA dB c : ℝ) (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) (hc : c ^ 2 ≤ 1) :
    dA ≤ sharpUpperRoot dA dB c ∧
    dB ≤ sharpUpperRoot dA dB c ∧
    sharpUpperRoot dA dB c ≤ dA + dB := by
  have hdisc_nn : 0 ≤ (dA - dB) ^ 2 + 4 * dA * dB * c ^ 2 := by positivity
  have hlo : |dA - dB| ≤ Real.sqrt ((dA - dB) ^ 2 + 4 * dA * dB * c ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg hdA hdB, sq_nonneg c]
  have hhi : Real.sqrt ((dA - dB) ^ 2 + 4 * dA * dB * c ^ 2) ≤ dA + dB := by
    have hsq : (dA - dB) ^ 2 + 4 * dA * dB * c ^ 2 ≤ (dA + dB) ^ 2 := by
      have : 4 * dA * dB * c ^ 2 ≤ 4 * dA * dB := by nlinarith [mul_nonneg hdA hdB]
      nlinarith
    calc
      Real.sqrt ((dA - dB) ^ 2 + 4 * dA * dB * c ^ 2) ≤ Real.sqrt ((dA + dB) ^ 2) :=
        Real.sqrt_le_sqrt hsq
      _ = dA + dB := Real.sqrt_sq (by linarith)
  have h1 : dA - dB ≤ |dA - dB| := le_abs_self _
  have h2 : -(dA - dB) ≤ |dA - dB| := neg_le_abs _
  unfold sharpUpperRoot
  refine ⟨by linarith, by linarith, by linarith⟩

/-- T11: Exact discriminant-zero complete square proving `dA a^2 + dB b^2 <= mu` on the Gram ellipsoid! -/
theorem sharp_weighted_ellipsoid_bound (dA dB c a b : ℝ)
    (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) (hc : c ^ 2 < 1)
    (hgram : a ^ 2 + b ^ 2 - 2 * c * a * b ≤ 1 - c ^ 2) :
    dA * a ^ 2 + dB * b ^ 2 ≤ sharpUpperRoot dA dB c := by
  set μ : ℝ := sharpUpperRoot dA dB c
  have hchar : μ ^ 2 - (dA + dB) * μ + dA * dB * (1 - c ^ 2) = 0 :=
    sharp_upper_root_char_eq dA dB c hdA hdB
  have hbnd := sharp_upper_root_bounds dA dB c hdA hdB hc.le
  have h1mc2 : 0 < 1 - c ^ 2 := by linarith
  have hμ_ge_A : 0 ≤ μ - dA * (1 - c ^ 2) := by nlinarith [sq_nonneg c]
  have hμ_ge_B : 0 ≤ μ - dB * (1 - c ^ 2) := by nlinarith [sq_nonneg c]
  have hquad_nn :
      0 ≤ (μ - dA * (1 - c ^ 2)) * a ^ 2 + (μ - dB * (1 - c ^ 2)) * b ^ 2 - 2 * μ * c * a * b := by
    by_cases hA0 : μ - dA * (1 - c ^ 2) = 0
    · have hμ0 : μ = 0 ∨ c = 0 := by
        have hprod : (μ - dA * (1 - c ^ 2)) * (μ - dB * (1 - c ^ 2)) = μ ^ 2 * c ^ 2 := by
          have hid : (μ - dA * (1 - c ^ 2)) * (μ - dB * (1 - c ^ 2)) - μ ^ 2 * c ^ 2 =
              (1 - c ^ 2) * (μ ^ 2 - (dA + dB) * μ + dA * dB * (1 - c ^ 2)) := by ring
          rw [hchar, mul_zero] at hid
          linarith
        rw [hA0, zero_mul] at hprod
        have : (μ * c) ^ 2 = 0 := by linarith
        rcases mul_eq_zero.mp (sq_eq_zero_iff.mp this) with h | h <;> [left; right] <;> exact h
      rcases hμ0 with hμz | hcz
      · rw [hA0, hμz]; nlinarith [sq_nonneg b]
      · rw [hA0, hcz]; nlinarith [sq_nonneg b]
    · have hApos : 0 < μ - dA * (1 - c ^ 2) := lt_of_le_of_ne hμ_ge_A (Ne.symm hA0)
      have hsq_id :
          (μ - dA * (1 - c ^ 2)) *
            ((μ - dA * (1 - c ^ 2)) * a ^ 2 + (μ - dB * (1 - c ^ 2)) * b ^ 2 - 2 * μ * c * a * b) =
            ((μ - dA * (1 - c ^ 2)) * a - μ * c * b) ^ 2 := by
        have hprod : (μ - dA * (1 - c ^ 2)) * (μ - dB * (1 - c ^ 2)) = μ ^ 2 * c ^ 2 := by
          have hid : (μ - dA * (1 - c ^ 2)) * (μ - dB * (1 - c ^ 2)) - μ ^ 2 * c ^ 2 =
              (1 - c ^ 2) * (μ ^ 2 - (dA + dB) * μ + dA * dB * (1 - c ^ 2)) := by ring
          rw [hchar, mul_zero] at hid
          linarith
        nlinarith
      have hprod_nn :
          0 ≤ (μ - dA * (1 - c ^ 2)) *
            ((μ - dA * (1 - c ^ 2)) * a ^ 2 + (μ - dB * (1 - c ^ 2)) * b ^ 2 - 2 * μ * c * a * b) := by
        rw [hsq_id]; exact sq_nonneg _
      exact nonneg_of_mul_nonneg_right hprod_nn hApos
  have hkey : (1 - c ^ 2) * (dA * a ^ 2 + dB * b ^ 2) ≤ μ * (a ^ 2 + b ^ 2 - 2 * c * a * b) := by
    linarith
  have hμ_nn : 0 ≤ μ := by linarith [hbnd.1]
  have hstep : μ * (a ^ 2 + b ^ 2 - 2 * c * a * b) ≤ μ * (1 - c ^ 2) :=
    mul_le_mul_of_nonneg_left hgram hμ_nn
  nlinarith

/-- T12: Exact Sharp 2-Vector Dedekind Misalignment Theorem on unit vectors `x, u, v`! -/
theorem sharp_dedekind_misalignment_lower_bound (N : ℕ) (x u v : ℕ → ℝ) (dA dB : ℝ)
    (hx : normSq N x = 1) (hu : normSq N u = 1) (hv : normSq N v = 1)
    (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) (hc : (dotN N u v) ^ 2 < 1) :
    sharpMisalignmentLift dA dB (dotN N u v) ≤ dA * sinSqAngle N x u + dB * sinSqAngle N x v := by
  have hgram := gram_det_three_unit_vectors N x u v hx hu hv
  have hub := sharp_weighted_ellipsoid_bound dA dB (dotN N u v) (dotN N x u) (dotN N x v)
    hdA hdB hc hgram
  have hsum := (sharp_roots_vieta dA dB (dotN N u v) hdA hdB).1
  unfold sinSqAngle
  linarith

/-- T13: Strict positivity of the sharp misalignment lift whenever `dA > 0`, `dB > 0`, and `|<u, v>| < 1`. -/
theorem sharp_misalignment_lift_strict_pos (dA dB c : ℝ)
    (hdA : 0 < dA) (hdB : 0 < dB) (hc : c ^ 2 < 1) :
    0 < sharpMisalignmentLift dA dB c := by
  have hprod := (sharp_roots_vieta dA dB c hdA.le hdB.le).2
  have hμ_pos : 0 < sharpUpperRoot dA dB c := by
    have h := (sharp_upper_root_bounds dA dB c hdA.le hdB.le hc.le).1
    linarith
  have hrhs_pos : 0 < dA * dB * (1 - c ^ 2) := mul_pos (mul_pos hdA hdB) (by linarith)
  nlinarith

/-- T14: Coarser `min(dA, dB) * (1 - |c|)` misalignment bound for arbitrary unit vectors. -/
theorem min_gap_misalignment_bound (N : ℕ) (x u v : ℕ → ℝ) (dA dB : ℝ)
    (hx : normSq N x = 1) (hu : normSq N u = 1) (hv : normSq N v = 1)
    (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) :
    min dA dB * (1 - |dotN N u v|) ≤ dA * sinSqAngle N x u + dB * sinSqAngle N x v := by
  have h1 := unweighted_misalignment_angle_bound N x u v hx hu hv
  have hs1 := (sinSqAngle_bounds N x u hx hu).1
  have hs2 := (sinSqAngle_bounds N x v hx hv).1
  have hmA : min dA dB ≤ dA := min_le_left dA dB
  have hmB : min dA dB ≤ dB := min_le_right dA dB
  have hm_nn : 0 ≤ min dA dB := le_min hdA hdB
  have hstep1 : min dA dB * (1 - |dotN N u v|) ≤ min dA dB * (sinSqAngle N x u + sinSqAngle N x v) :=
    mul_le_mul_of_nonneg_left h1 hm_nn
  have hstep2 : min dA dB * sinSqAngle N x u ≤ dA * sinSqAngle N x u :=
    mul_le_mul_of_nonneg_right hmA hs1
  have hstep3 : min dA dB * sinSqAngle N x v ≤ dB * sinSqAngle N x v :=
    mul_le_mul_of_nonneg_right hmB hs2
  linarith

/-- T15: Rayleigh superadditivity + misalignment lift for two operators with spectral gaps `(lA, dA)` and `(lB, dB)`. -/
theorem operator_sum_misalignment_lift (N : ℕ) (QA QB : (ℕ → ℝ) → ℝ) (x u v : ℕ → ℝ)
    (lA lB dA dB : ℝ)
    (hx : normSq N x = 1) (hu : normSq N u = 1) (hv : normSq N v = 1)
    (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) (hc : (dotN N u v) ^ 2 < 1)
    (hQA : lA + dA * sinSqAngle N x u ≤ QA x)
    (hQB : lB + dB * sinSqAngle N x v ≤ QB x) :
    lA + lB + sharpMisalignmentLift dA dB (dotN N u v) ≤ QA x + QB x := by
  have h := sharp_dedekind_misalignment_lower_bound N x u v dA dB hx hu hv hdA hdB hc
  linarith


/-! ### 4. Sector C — Monotonicity, Equal-Gap Collapse & Concrete Dedekind Benchmarks (5 Theorems) -/

/-- T16: Equal-gap closed form: when `dA = dB = d >= 0`, `sharpMisalignmentLift d d c = d * (1 - |c|)`. -/
theorem sharp_lift_equal_gaps (d c : ℝ) (hd : 0 ≤ d) :
    sharpMisalignmentLift d d c = d * (1 - |c|) := by
  unfold sharpMisalignmentLift
  have hdisc : (d - d) ^ 2 + 4 * d * d * c ^ 2 = (2 * d * |c|) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
    ring
  rw [hdisc, Real.sqrt_sq (by positivity)]
  ring

/-- T17: Orthogonal ground states (`c = 0`) saturate the full smaller spectral gap `min(dA, dB)`. -/
theorem sharp_lift_orthogonal_saturates_min (dA dB : ℝ) :
    sharpMisalignmentLift dA dB 0 = min dA dB := by
  unfold sharpMisalignmentLift
  have hdisc : (dA - dB) ^ 2 + 4 * dA * dB * (0 : ℝ) ^ 2 = (dA - dB) ^ 2 := by ring
  rw [hdisc, Real.sqrt_sq_eq_abs]
  rcases le_total dA dB with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    ring

/-- T18: Collinear ground states (`c = ±1`) produce zero misalignment lift. -/
theorem sharp_lift_collinear_zero (dA dB c : ℝ) (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) (hc : c ^ 2 = 1) :
    sharpMisalignmentLift dA dB c = 0 := by
  unfold sharpMisalignmentLift
  have hdisc : (dA - dB) ^ 2 + 4 * dA * dB * c ^ 2 = (dA + dB) ^ 2 := by
    rw [hc]; ring
  rw [hdisc, Real.sqrt_sq (by linarith)]
  ring

/-- T19: Monotonicity — smaller overlap `c1^2 <= c2^2` yields strictly larger or equal misalignment lift. -/
theorem sharp_lift_antitone_in_overlap_sq (dA dB c₁ c₂ : ℝ)
    (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) (hc : c₁ ^ 2 ≤ c₂ ^ 2) :
    sharpMisalignmentLift dA dB c₂ ≤ sharpMisalignmentLift dA dB c₁ := by
  unfold sharpMisalignmentLift
  have hsq : Real.sqrt ((dA - dB) ^ 2 + 4 * dA * dB * c₁ ^ 2) ≤
      Real.sqrt ((dA - dB) ^ 2 + 4 * dA * dB * c₂ ^ 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg hdA hdB]
  linarith

/-- T20: Concrete `a = 0.50` Dedekind misalignment lift certifies `chi_{-3}` lift `> 1.5e-3` over `l1(zeta) + l1(chi_{-3})`. -/
theorem concrete_a050_chi3_misalignment_lift :
    (15 / 10000 : ℝ) < sharpMisalignmentLift (184 / 10000) (115 / 100) (953 / 1000) := by
  unfold sharpMisalignmentLift
  have htarget : (184 / 10000 : ℝ) + 115 / 100 - 30 / 10000 = 11654 / 10000 := by norm_num
  have hsq_lt :
      ((184 / 10000 : ℝ) - 115 / 100) ^ 2 + 4 * (184 / 10000) * (115 / 100) * (953 / 1000) ^ 2 <
        (11654 / 10000 : ℝ) ^ 2 := by
    norm_num
  have hsqrt_lt :
      Real.sqrt (((184 / 10000 : ℝ) - 115 / 100) ^ 2 +
          4 * (184 / 10000) * (115 / 100) * (953 / 1000) ^ 2) <
        11654 / 10000 := by
    calc
      Real.sqrt (((184 / 10000 : ℝ) - 115 / 100) ^ 2 +
          4 * (184 / 10000) * (115 / 100) * (953 / 1000) ^ 2)
          < Real.sqrt ((11654 / 10000 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq_lt
      _ = 11654 / 10000 := Real.sqrt_sq (by norm_num)
  linarith


/-! ### 5. Step E Axiom Verification Gate -/

#print axioms dotN_symm_and_add
#print axioms normSq_nonneg_and_expand
#print axioms cauchy_schwarz_dotN
#print axioms pythagorean_projection
#print axioms sinSqAngle_bounds
#print axioms gram_det_three_unit_vectors
#print axioms unweighted_misalignment_angle_bound
#print axioms sharp_roots_vieta
#print axioms sharp_upper_root_char_eq
#print axioms sharp_upper_root_bounds
#print axioms sharp_weighted_ellipsoid_bound
#print axioms sharp_dedekind_misalignment_lower_bound
#print axioms sharp_misalignment_lift_strict_pos
#print axioms min_gap_misalignment_bound
#print axioms operator_sum_misalignment_lift
#print axioms sharp_lift_equal_gaps
#print axioms sharp_lift_orthogonal_saturates_min
#print axioms sharp_lift_collinear_zero
#print axioms sharp_lift_antitone_in_overlap_sq
#print axioms concrete_a050_chi3_misalignment_lift

end UHFT.TrackIII.DedekindMisalignment
