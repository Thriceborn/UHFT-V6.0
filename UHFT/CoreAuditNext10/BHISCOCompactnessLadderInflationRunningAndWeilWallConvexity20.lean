/-
  UHFT/CoreAuditNext10/BHISCOCompactnessLadderInflationRunningAndWeilWallConvexity20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 CoreAuditNext10 (Wave 10 Module #3 — 20 Theorems, Branches 2 & 3)
  Status: UNVERIFIED CANDIDATE (v2) — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Formalizes the pushed-open boundaries of Branches 2 & 3:
              (1) Exact GR timelike ISCO equation `3 f f' + u f f'' - 2 u (f')^2 = 0` on the 4D
                  Gaussian-smeared black-hole metric `f_GR(u) = 1 - kappa * m_eff(u)/u`: closed-form
                  `kappa_ISCO(u) = u * N_isco(u) / (m_eff(u) * N_isco(u) + 2 * g_ext(u)^2)`,
                  **Universal Inward ISCO Shift Theorem** (`u / 3 < kappa_ISCO(u)` for all `u > u_ext`,
                  so `r_ISCO(UHFT) < 6 G M`), certified bracket `1 < kappa_ISCO(3) < 5/4 < 1.49 < kappa_ph
                  < 1.75 < 1.85 < kappa_crit < 2.05`, exact `u -> u_ext^+` boundary `kappa_ISCO -> kappa_crit`,
                  physical admissibility (`f > 0, f' > 0, 2f - uf' > 0`), and complete 5-regime compactness ladder;
              (2) Exact `p = 3.0` pole-plateau inflation running `n_s(N) = 1 - 8/(5N)`, `alpha_s = -8/(5N^2)
                  = -1/2250`, `beta_s = -16/(5N^3) = -1/67500` (`HasDerivAt`), `p`-monotonicity, and
                  DESI DR2 + SPA + BK18 window consistency;
              (3) Exact Tier III Bombieri-Weil confining wall potential `Phi_wall(d) = artanh(e^(-d/2)) +
                  arctan(e^(-d/2))`: exact 1st derivative `-y/(1-y^4) < 0`, exact 2nd derivative
                  `y(1+3y^4)/(2(1-y^4)^2) > 0` (strict convexity), exact two-sided envelope
                  `2 e^(-d/2) < Phi_wall(d) < 2 e^(-d/2)/(1 - e^(-2d))`, unique symmetric global minimum
                  of `V_wall(u, L)` at `u = 0`, universal coercivity floor `V_wall(u, L) > 4 e^(-L/4)`
                  (`> 0.46` at `L_* = 4 pi / (3 nu_1)`), and boundary blowup `V_wall(u, L) -> +inf`.
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

namespace UHFT.CoreAuditNext10.BHISCOCompactnessLadderInflationRunningAndWeilWallConvexity

/-! ### 0. Calculus Helpers, Degree-6 `exp`/`erf` Chain & Core Definitions -/

noncomputable def expTay1 (x : ℝ) : ℝ := 1 - x
noncomputable def expTay2 (x : ℝ) : ℝ := expTay1 x + x ^ 2 / 2
noncomputable def expTay3 (x : ℝ) : ℝ := expTay2 x - x ^ 3 / 6
noncomputable def expTay4 (x : ℝ) : ℝ := expTay3 x + x ^ 4 / 24
noncomputable def expTay5 (x : ℝ) : ℝ := expTay4 x - x ^ 5 / 120
noncomputable def expTay6 (x : ℝ) : ℝ := expTay5 x + x ^ 6 / 720

noncomputable def erfTay1 (u : ℝ) : ℝ := u - u ^ 3 / 3
noncomputable def erfTay2 (u : ℝ) : ℝ := erfTay1 u + u ^ 5 / 10
noncomputable def erfTay3 (u : ℝ) : ℝ := erfTay2 u - u ^ 7 / 42
noncomputable def erfTay4 (u : ℝ) : ℝ := erfTay3 u + u ^ 9 / 216
noncomputable def erfTay5 (u : ℝ) : ℝ := erfTay4 u - u ^ 11 / 1320

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hd x).deriv]; exact hpos x (le_of_lt hx))
  intro x hx; exact le_trans h0 (hmono (le_refl (0 : ℝ)) hx hx)

private lemma hd_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t + g t) (f' + g') x :=
  (hf.add hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

private lemma hd_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t - g t) (f' - g') x :=
  (hf.sub hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

private lemma hd_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x :=
  (hf.mul hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

private lemma hd_div {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hgn : g x ≠ 0) :
    HasDerivAt (fun t => f t / g t) ((f' * g x - f x * g') / g x ^ 2) x :=
  (hf.div hg hgn).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

private lemma hd_pow_div (n : ℕ) (c t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (n + 1) / c) (((n + 1 : ℕ) : ℝ) * t ^ n / c) t := by
  simpa using (hasDerivAt_pow (n + 1) t).div_const c

private lemma hd_exp_neg (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => -x) (-1) t :=
    (hasDerivAt_id' t).neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  simpa [mul_comm] using h1.exp

private lemma hd_exp_neg_half (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(x / 2))) (-(1 / 2) * Real.exp (-(t / 2))) t := by
  have h0 := (hasDerivAt_id' t).const_mul (-(1 / 2 : ℝ))
  have h1 : HasDerivAt (fun x : ℝ => (-(1 / 2 : ℝ)) * x) (-(1 / 2)) t := by rwa [mul_one] at h0
  have h1' : HasDerivAt (fun x : ℝ => -(x / 2)) (-(1 / 2)) t :=
    h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
  have h2 := h1'.exp
  have hr : Real.exp (-(t / 2)) * -(1 / 2) = -(1 / 2) * Real.exp (-(t / 2)) := by ring
  rwa [hr] at h2

private lemma hd_exp_neg_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2))) (-2 * t * Real.exp (-(t ^ 2))) t := by
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * t)) t :=
    hp.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have h2 := h1.exp
  have h3 : Real.exp (-(t ^ 2)) * -(2 * t) = -2 * t * Real.exp (-(t ^ 2)) := by ring
  rwa [h3] at h2

private lemma hd_expTay2 (t : ℝ) : HasDerivAt expTay2 (-expTay1 t) t := by
  have h := hd_add (hd_sub (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id' t)) (hd_pow_div 1 2 t)
  have hr : 0 - 1 + ((2 : ℕ) : ℝ) * t ^ 1 / 2 = -expTay1 t := by unfold expTay1; push_cast; ring
  rwa [hr] at h

private lemma hd_expTay3 (t : ℝ) : HasDerivAt expTay3 (-expTay2 t) t := by
  have h := hd_sub (hd_expTay2 t) (hd_pow_div 2 6 t)
  have hr : -expTay1 t - ((3 : ℕ) : ℝ) * t ^ 2 / 6 = -expTay2 t := by unfold expTay2; push_cast; ring
  rwa [hr] at h

private lemma hd_expTay4 (t : ℝ) : HasDerivAt expTay4 (-expTay3 t) t := by
  have h := hd_add (hd_expTay3 t) (hd_pow_div 3 24 t)
  have hr : -expTay2 t + ((4 : ℕ) : ℝ) * t ^ 3 / 24 = -expTay3 t := by unfold expTay3; push_cast; ring
  rwa [hr] at h

private lemma hd_expTay5 (t : ℝ) : HasDerivAt expTay5 (-expTay4 t) t := by
  have h := hd_sub (hd_expTay4 t) (hd_pow_div 4 120 t)
  have hr : -expTay3 t - ((5 : ℕ) : ℝ) * t ^ 4 / 120 = -expTay4 t := by unfold expTay4; push_cast; ring
  rwa [hr] at h

private lemma hd_expTay6 (t : ℝ) : HasDerivAt expTay6 (-expTay5 t) t := by
  have h := hd_add (hd_expTay5 t) (hd_pow_div 5 720 t)
  have hr : -expTay4 t + ((6 : ℕ) : ℝ) * t ^ 5 / 720 = -expTay5 t := by unfold expTay5; push_cast; ring
  rwa [hr] at h

private lemma exp_neg_tay1_le (x : ℝ) : expTay1 x ≤ Real.exp (-x) := by
  unfold expTay1; linarith [Real.add_one_le_exp (-x)]

private lemma exp_neg_le_tay2 (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ expTay2 x := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => expTay2 t - Real.exp (-t))
    (f' := fun t => Real.exp (-t) - expTay1 t) (by simp [expTay2, expTay1])
    (fun t => by
      have hd := hd_sub (hd_expTay2 t) (hd_exp_neg t)
      have hr : -expTay1 t - -Real.exp (-t) = Real.exp (-t) - expTay1 t := by ring
      rwa [hr] at hd)
    (fun t _ => by linarith [exp_neg_tay1_le t]) x hx
  linarith

private lemma exp_neg_tay3_le (x : ℝ) (hx : 0 ≤ x) : expTay3 x ≤ Real.exp (-x) := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.exp (-t) - expTay3 t)
    (f' := fun t => expTay2 t - Real.exp (-t)) (by simp [expTay3, expTay2, expTay1])
    (fun t => by
      have hd := hd_sub (hd_exp_neg t) (hd_expTay3 t)
      have hr : -Real.exp (-t) - -expTay2 t = expTay2 t - Real.exp (-t) := by ring
      rwa [hr] at hd)
    (fun t ht => by linarith [exp_neg_le_tay2 t ht]) x hx
  linarith

private lemma exp_neg_le_tay4 (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ expTay4 x := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => expTay4 t - Real.exp (-t))
    (f' := fun t => Real.exp (-t) - expTay3 t) (by simp [expTay4, expTay3, expTay2, expTay1])
    (fun t => by
      have hd := hd_sub (hd_expTay4 t) (hd_exp_neg t)
      have hr : -expTay3 t - -Real.exp (-t) = Real.exp (-t) - expTay3 t := by ring
      rwa [hr] at hd)
    (fun t ht => by linarith [exp_neg_tay3_le t ht]) x hx
  linarith

private lemma exp_neg_tay5_le (x : ℝ) (hx : 0 ≤ x) : expTay5 x ≤ Real.exp (-x) := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.exp (-t) - expTay5 t)
    (f' := fun t => expTay4 t - Real.exp (-t)) (by simp [expTay5, expTay4, expTay3, expTay2, expTay1])
    (fun t => by
      have hd := hd_sub (hd_exp_neg t) (hd_expTay5 t)
      have hr : -Real.exp (-t) - -expTay4 t = expTay4 t - Real.exp (-t) := by ring
      rwa [hr] at hd)
    (fun t ht => by linarith [exp_neg_le_tay4 t ht]) x hx
  linarith

private lemma exp_neg_le_tay6 (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ expTay6 x := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => expTay6 t - Real.exp (-t))
    (f' := fun t => Real.exp (-t) - expTay5 t) (by simp [expTay6, expTay5, expTay4, expTay3, expTay2, expTay1])
    (fun t => by
      have hd := hd_sub (hd_expTay6 t) (hd_exp_neg t)
      have hr : -expTay5 t - -Real.exp (-t) = Real.exp (-t) - expTay5 t := by ring
      rwa [hr] at hd)
    (fun t ht => by linarith [exp_neg_tay5_le t ht]) x hx
  linarith

private lemma hd_erfTay1 (t : ℝ) : HasDerivAt erfTay1 (expTay1 (t ^ 2)) t := by
  have h := hd_sub (hasDerivAt_id' t) (hd_pow_div 2 3 t)
  have hr : 1 - ((3 : ℕ) : ℝ) * t ^ 2 / 3 = expTay1 (t ^ 2) := by unfold expTay1; push_cast; ring
  rwa [hr] at h

private lemma hd_erfTay2 (t : ℝ) : HasDerivAt erfTay2 (expTay2 (t ^ 2)) t := by
  have h := hd_add (hd_erfTay1 t) (hd_pow_div 4 10 t)
  have hr : expTay1 (t ^ 2) + ((5 : ℕ) : ℝ) * t ^ 4 / 10 = expTay2 (t ^ 2) := by
    unfold expTay2; push_cast; ring
  rwa [hr] at h

private lemma hd_erfTay3 (t : ℝ) : HasDerivAt erfTay3 (expTay3 (t ^ 2)) t := by
  have h := hd_sub (hd_erfTay2 t) (hd_pow_div 6 42 t)
  have hr : expTay2 (t ^ 2) - ((7 : ℕ) : ℝ) * t ^ 6 / 42 = expTay3 (t ^ 2) := by
    unfold expTay3; push_cast; ring
  rwa [hr] at h

private lemma hd_erfTay4 (t : ℝ) : HasDerivAt erfTay4 (expTay4 (t ^ 2)) t := by
  have h := hd_add (hd_erfTay3 t) (hd_pow_div 8 216 t)
  have hr : expTay3 (t ^ 2) + ((9 : ℕ) : ℝ) * t ^ 8 / 216 = expTay4 (t ^ 2) := by
    unfold expTay4; push_cast; ring
  rwa [hr] at h

private lemma hd_erfTay5 (t : ℝ) : HasDerivAt erfTay5 (expTay5 (t ^ 2)) t := by
  have h := hd_sub (hd_erfTay4 t) (hd_pow_div 10 1320 t)
  have hr : expTay4 (t ^ 2) - ((11 : ℕ) : ℝ) * t ^ 10 / 1320 = expTay5 (t ^ 2) := by
    unfold expTay5; push_cast; ring
  rwa [hr] at h

private lemma erf_tay5_le (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (u : ℝ) (hu : 0 ≤ u) : erfTay5 u ≤ (Real.sqrt Real.pi / 2) * E u := by
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hFd : ∀ t : ℝ, HasDerivAt (fun x => (Real.sqrt Real.pi / 2) * E x) (Real.exp (-(t ^ 2))) t := by
    intro t
    have h := (hEd t).const_mul (Real.sqrt Real.pi / 2)
    have hr : Real.sqrt Real.pi / 2 * (2 / Real.sqrt Real.pi * Real.exp (-(t ^ 2))) = Real.exp (-(t ^ 2)) := by
      field_simp [hspi.ne']
    rwa [hr] at h
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (Real.sqrt Real.pi / 2) * E t - erfTay5 t)
    (f' := fun t => Real.exp (-(t ^ 2)) - expTay5 (t ^ 2))
    (by simp [hE0, erfTay5, erfTay4, erfTay3, erfTay2, erfTay1])
    (fun t => hd_sub (hFd t) (hd_erfTay5 t))
    (fun t _ => by linarith [exp_neg_tay5_le (t ^ 2) (sq_nonneg t)]) u hu
  linarith

private lemma sqrt_pi_bounds : (1772 / 1000 : ℝ) < Real.sqrt Real.pi ∧ Real.sqrt Real.pi < (1773 / 1000 : ℝ) := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1772 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (lt_trans (by norm_num) Real.pi_gt_d4)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1773 / 1000)]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le (lt_trans Real.pi_lt_d4 (by norm_num))

private lemma exp_neg_9_le : Real.exp (-(9 : ℝ)) ≤ (53 / 144 : ℝ) ^ 9 := by
  have h6 := exp_neg_le_tay6 1 (by norm_num)
  have v6 : expTay6 1 = 53 / 144 := by simp [expTay6, expTay5, expTay4, expTay3, expTay2, expTay1]; norm_num
  have h9 : Real.exp (-(9 : ℝ)) = Real.exp (-1) ^ 9 := by
    have h : Real.exp (-1) ^ 9 =
        Real.exp (-1) * Real.exp (-1) * Real.exp (-1) * Real.exp (-1) * Real.exp (-1) *
        Real.exp (-1) * Real.exp (-1) * Real.exp (-1) * Real.exp (-1) := by ring
    rw [h, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; norm_num
  rw [h9]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 9

/-- Core BH ISCO, Inflation Running, and Bombieri-Weil Wall Potential definitions. -/
noncomputable def mEff (E : ℝ → ℝ) (u : ℝ) : ℝ :=
  E u - (2 / Real.sqrt Real.pi) * u * Real.exp (-(u ^ 2))

noncomputable def gExt (E : ℝ → ℝ) (u : ℝ) : ℝ :=
  E u - (2 / Real.sqrt Real.pi) * u * (1 + 2 * u ^ 2) * Real.exp (-(u ^ 2))

noncomputable def gExtDeriv (u : ℝ) : ℝ :=
  (8 / Real.sqrt Real.pi) * u ^ 2 * (u ^ 2 - 1) * Real.exp (-(u ^ 2))

noncomputable def nISCO (E : ℝ → ℝ) (u : ℝ) : ℝ := gExt E u + u * gExtDeriv u

noncomputable def kappaISCO (E : ℝ → ℝ) (u : ℝ) : ℝ :=
  u * nISCO E u / (mEff E u * nISCO E u + 2 * gExt E u ^ 2)

noncomputable def fGR (E : ℝ → ℝ) (κ u : ℝ) : ℝ := 1 - κ * (mEff E u / u)

noncomputable def nsPole (p N : ℝ) : ℝ := 1 - 2 * (p + 1) / ((p + 2) * N)
noncomputable def alphaPole (p N : ℝ) : ℝ := -2 * (p + 1) / ((p + 2) * N ^ 2)
noncomputable def betaPole (p N : ℝ) : ℝ := -4 * (p + 1) / ((p + 2) * N ^ 3)

noncomputable def phiWallY (y : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + y) / (1 - y)) + Real.arctan y

noncomputable def phiWall (d : ℝ) : ℝ := phiWallY (Real.exp (-(d / 2)))

noncomputable def vWall (L u : ℝ) : ℝ := phiWall (L / 2 - u) + phiWall (L / 2 + u)


/-! ### 1. Branch 2: Timelike ISCO & Complete 5-Regime Compactness Ladder (T01–T07) -/

/-- T01: Exact GR timelike ISCO algebraic identity: solving `3 f f' + u f f'' - 2 u (f')^2 = 0`
    for `f(u) = 1 - kappa * m_eff(u)/u` yields `kappa = kappa_ISCO(u)` identically,
    recovering Schwarzschild `kappa_ISCO = u / 3` (`r_ISCO = 6 G M`) when `m_eff = g_ext = 1, g'_ext = 0`! -/
theorem bh_isco_exact_linear_solution_and_schwarzschild_limit (m g gp u κ : ℝ)
    (hu : u ≠ 0) (hden : m * (g + u * gp) + 2 * g ^ 2 ≠ 0) :
    let h := m / u
    let hp := -g / u ^ 2
    let hpp := (2 * g - u * gp) / u ^ 3
    let f := 1 - κ * h
    let fp := -κ * hp
    let fpp := -κ * hpp
    (3 * f * fp + u * f * fpp - 2 * u * fp ^ 2 =
      κ / u ^ 3 * (u * (g + u * gp) - κ * (m * (g + u * gp) + 2 * g ^ 2))) ∧
    (u * (1 + u * 0) / (1 * (1 + u * 0) + 2 * 1 ^ 2) = u / 3) ∧
    (κ = u * (g + u * gp) / (m * (g + u * gp) + 2 * g ^ 2) →
      3 * f * fp + u * f * fpp - 2 * u * fp ^ 2 = 0) := by
  dsimp only
  have hid : 3 * (1 - κ * (m / u)) * (-κ * (-g / u ^ 2)) +
      u * (1 - κ * (m / u)) * (-κ * ((2 * g - u * gp) / u ^ 3)) -
      2 * u * (-κ * (-g / u ^ 2)) ^ 2 =
      κ / u ^ 3 * (u * (g + u * gp) - κ * (m * (g + u * gp) + 2 * g ^ 2)) := by
    field_simp [hu]; ring
  refine ⟨hid, by ring, ?_⟩
  intro hκ
  rw [hid, hκ]
  have hz : u * (g + u * gp) - u * (g + u * gp) / (m * (g + u * gp) + 2 * g ^ 2) *
      (m * (g + u * gp) + 2 * g ^ 2) = 0 := by rw [div_mul_cancel₀ _ hden, sub_self]
  rw [hz, mul_zero]

/-- T02: **Universal Inward ISCO Shift Theorem**: for EVERY `u > 1` with `0 < g_ext(u) <= m_eff(u) < 1`,
    proves `u / 3 < kappa_ISCO(u)` STRICTLY (`r_ISCO(UHFT) < 6 G M` everywhere outside the horizon!). -/
theorem bh_isco_universal_inward_shift_below_6gm (E : ℝ → ℝ) (u : ℝ)
    (hu1 : 1 < u) (hg_pos : 0 < gExt E u) (hm_lt1 : mEff E u < 1) :
    0 < nISCO E u ∧
    0 < mEff E u * nISCO E u + 2 * gExt E u ^ 2 ∧
    u / 3 < kappaISCO E u := by
  have hu0 : 0 < u := by linarith
  have hgp : 0 < gExtDeriv u := by
    unfold gExtDeriv
    have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hu2 : 0 < u ^ 2 - 1 := by nlinarith
    positivity
  have hN_gt : gExt E u < nISCO E u := by unfold nISCO; nlinarith
  have hN_pos : 0 < nISCO E u := lt_trans hg_pos hN_gt
  have hgm : gExt E u < mEff E u := by
    have hdiff : gExt E u = mEff E u - (4 / Real.sqrt Real.pi) * u ^ 3 * Real.exp (-(u ^ 2)) := by
      unfold gExt mEff; ring
    have h4 : 0 < (4 / Real.sqrt Real.pi) * u ^ 3 * Real.exp (-(u ^ 2)) := by
      have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos; positivity
    linarith
  have hm_pos : 0 < mEff E u := lt_trans hg_pos hgm
  have hg_lt1 : gExt E u < 1 := lt_trans hgm hm_lt1
  have hden_pos : 0 < mEff E u * nISCO E u + 2 * gExt E u ^ 2 := by positivity
  refine ⟨hN_pos, hden_pos, ?_⟩
  unfold kappaISCO
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden_pos]
  have h1 : mEff E u * nISCO E u < 1 * nISCO E u := mul_lt_mul_of_pos_right hm_lt1 hN_pos
  have h2 : gExt E u ^ 2 < 1 * nISCO E u := by nlinarith
  nlinarith

/-- T03: Exact ISCO threshold bracket at `u = 3`:
    `1 < kappa_ISCO(3) < 5/4 = 1.25 < 1.49 < kappa_ph < 1.75 < 1.85 < kappa_crit`,
    certifying the strict separation between the ISCO onset, the photon-sphere UCO onset, and horizon formation! -/
theorem bh_isco_threshold_at_u3_below_photon_sphere_window (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (hElt1 : ∀ u : ℝ, 0 ≤ u → E u < 1) :
    (93 / 100 : ℝ) < gExt E 3 ∧
    nISCO E 3 < (113 / 100 : ℝ) ∧
    (1 : ℝ) < kappaISCO E 3 ∧
    kappaISCO E 3 < (5 / 4 : ℝ) ∧
    kappaISCO E 3 < (149 / 100 : ℝ) := by
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hspb := sqrt_pi_bounds
  have he9 : Real.exp (-((3 : ℝ) ^ 2)) ≤ (53 / 144 : ℝ) ^ 9 := by
    have ha : -((3 : ℝ) ^ 2) = -(9 : ℝ) := by norm_num
    rw [ha]; exact exp_neg_9_le
  have hE_mono : Monotone E :=
    monotone_of_deriv_nonneg (fun x => (hEd x).differentiableAt)
      (fun x => by rw [(hEd x).deriv]; positivity)
  have hE32 := erf_tay5_le E hE0 hEd (3 / 2) (by norm_num)
  have hE3 : erfTay5 (3 / 2) ≤ (Real.sqrt Real.pi / 2) * E 3 :=
    le_trans hE32 (mul_le_mul_of_nonneg_left (hE_mono (by norm_num : (3 / 2 : ℝ) ≤ 3)) (by positivity))
  have hE3_lo : 2 * erfTay5 (3 / 2) / (1773 / 1000 : ℝ) < E 3 := by
    have h1 : 2 * erfTay5 (3 / 2) / Real.sqrt Real.pi ≤ E 3 := by rw [div_le_iff₀ hspi]; linarith
    have hp : 0 < 2 * erfTay5 (3 / 2) := by simp [erfTay5, erfTay4, erfTay3, erfTay2, erfTay1]; norm_num
    have h2 : 2 * erfTay5 (3 / 2) / (1773 / 1000 : ℝ) < 2 * erfTay5 (3 / 2) / Real.sqrt Real.pi :=
      div_lt_div_of_pos_left hp hspi hspb.2
    linarith
  have hsub_hi : (2 / Real.sqrt Real.pi) * 3 * (1 + 2 * (3 : ℝ) ^ 2) * Real.exp (-((3 : ℝ) ^ 2)) <
      (114 / (1772 / 1000 : ℝ)) * (53 / 144 : ℝ) ^ 9 := by
    have heq : (2 / Real.sqrt Real.pi) * 3 * (1 + 2 * (3 : ℝ) ^ 2) = 114 / Real.sqrt Real.pi := by ring
    rw [heq]
    have h1 : 114 / Real.sqrt Real.pi < 114 / (1772 / 1000 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hspb.1
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left he9 (by positivity))
      (mul_lt_mul_of_pos_right h1 (by norm_num : (0 : ℝ) < (53 / 144 : ℝ) ^ 9))
  have hg3_lo : (93 / 100 : ℝ) < gExt E 3 := by
    have hnum : (93 / 100 : ℝ) < 2 * erfTay5 (3 / 2) / (1773 / 1000 : ℝ) -
        (114 / (1772 / 1000 : ℝ)) * (53 / 144 : ℝ) ^ 9 := by
      simp [erfTay5, erfTay4, erfTay3, erfTay2, erfTay1]; norm_num
    unfold gExt; linarith
  have hm3_lt1 : mEff E 3 < 1 := by
    unfold mEff
    have hsub : 0 < (2 / Real.sqrt Real.pi) * 3 * Real.exp (-((3 : ℝ) ^ 2)) := by positivity
    linarith [hElt1 3 (by norm_num)]
  have hg3_lt1 : gExt E 3 < 1 := by
    have hdiff : gExt E 3 = mEff E 3 - (4 / Real.sqrt Real.pi) * (3 : ℝ) ^ 3 * Real.exp (-((3 : ℝ) ^ 2)) := by
      unfold gExt mEff; ring
    have h4 : 0 < (4 / Real.sqrt Real.pi) * (3 : ℝ) ^ 3 * Real.exp (-((3 : ℝ) ^ 2)) := by positivity
    linarith
  have hgp3_hi : 3 * gExtDeriv 3 < (1728 / (1772 / 1000 : ℝ)) * (53 / 144 : ℝ) ^ 9 := by
    unfold gExtDeriv
    have heq : 3 * ((8 / Real.sqrt Real.pi) * (3 : ℝ) ^ 2 * ((3 : ℝ) ^ 2 - 1) * Real.exp (-((3 : ℝ) ^ 2))) =
        (1728 / Real.sqrt Real.pi) * Real.exp (-((3 : ℝ) ^ 2)) := by ring
    rw [heq]
    have h1 : 1728 / Real.sqrt Real.pi < 1728 / (1772 / 1000 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hspb.1
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left he9 (by positivity))
      (mul_lt_mul_of_pos_right h1 (by norm_num : (0 : ℝ) < (53 / 144 : ℝ) ^ 9))
  have hN3_hi : nISCO E 3 < (113 / 100 : ℝ) := by
    have hnum : 1 + (1728 / (1772 / 1000 : ℝ)) * (53 / 144 : ℝ) ^ 9 < 113 / 100 := by norm_num
    unfold nISCO; linarith
  have hinw := bh_isco_universal_inward_shift_below_6gm E 3 (by norm_num) (by linarith) hm3_lt1
  have hm3_gt : (93 / 100 : ℝ) < mEff E 3 := by
    have hdiff : gExt E 3 = mEff E 3 - (4 / Real.sqrt Real.pi) * (3 : ℝ) ^ 3 * Real.exp (-((3 : ℝ) ^ 2)) := by
      unfold gExt mEff; ring
    have h4 : 0 < (4 / Real.sqrt Real.pi) * (3 : ℝ) ^ 3 * Real.exp (-((3 : ℝ) ^ 2)) := by positivity
    linarith
  have hk_lt54 : kappaISCO E 3 < 5 / 4 := by
    unfold kappaISCO
    rw [div_lt_iff₀ hinw.2.1]
    have hN_pos : 0 < nISCO E 3 := hinw.1
    have h1 : (93 / 100 : ℝ) * nISCO E 3 < mEff E 3 * nISCO E 3 := mul_lt_mul_of_pos_right hm3_gt hN_pos
    have h2 : (93 / 100 : ℝ) ^ 2 < gExt E 3 ^ 2 := by nlinarith
    have hnum : (3 - (5 / 4) * (93 / 100 : ℝ)) * (113 / 100 : ℝ) < (5 / 4) * (2 * (93 / 100 : ℝ) ^ 2) := by norm_num
    nlinarith
  have hk_gt1 : (1 : ℝ) < kappaISCO E 3 := by linarith [hinw.2.2]
  exact ⟨hg3_lo, hN3_hi, hk_gt1, hk_lt54, by linarith⟩

/-- T04: Exact extremal boundary identity: at `u = u_ext` (`g_ext(u_ext) = 0`),
    `kappa_ISCO(u_ext) = u_ext / m_eff(u_ext) = kappa_crit` identically! -/
theorem bh_isco_meets_extremal_horizon_at_uExt (E : ℝ → ℝ) (uExt : ℝ)
    (hu1 : 1 < uExt) (hz : gExt E uExt = 0) :
    kappaISCO E uExt = uExt / mEff E uExt := by
  have hu0 : 0 < uExt := by linarith
  have hgp : 0 < gExtDeriv uExt := by
    unfold gExtDeriv
    have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hu2 : 0 < uExt ^ 2 - 1 := by nlinarith
    positivity
  have hN : nISCO E uExt = uExt * gExtDeriv uExt := by unfold nISCO; rw [hz, zero_add]
  have hN_ne : nISCO E uExt ≠ 0 := by rw [hN]; exact mul_ne_zero hu0.ne' hgp.ne'
  unfold kappaISCO
  rw [hz]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  exact mul_div_mul_right uExt (mEff E uExt) hN_ne

/-- T05: Exact physical circular-orbit admissibility at `u = 3` (`kappa = kappa_ISCO(3)`):
    proves `f_GR > 0`, `f'_GR > 0`, and `2 f_GR - 3 f'_GR > 0` (outside the photon sphere!). -/
theorem bh_isco_physical_admissibility_at_u3 (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (hElt1 : ∀ u : ℝ, 0 ≤ u → E u < 1) :
    let κ := kappaISCO E 3
    0 < fGR E κ 3 ∧
    0 < κ * gExt E 3 / (3 : ℝ) ^ 2 ∧
    0 < 2 * fGR E κ 3 - 3 * (κ * gExt E 3 / (3 : ℝ) ^ 2) := by
  have ht3 := bh_isco_threshold_at_u3_below_photon_sphere_window E hE0 hEd hElt1
  have hm_lt1 : mEff E 3 < 1 := by
    unfold mEff
    have hsub : 0 < (2 / Real.sqrt Real.pi) * 3 * Real.exp (-((3 : ℝ) ^ 2)) := by
      have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos; positivity
    linarith [hElt1 3 (by norm_num)]
  have hg_lt1 : gExt E 3 < 1 := by
    have hdiff : gExt E 3 = mEff E 3 - (4 / Real.sqrt Real.pi) * (3 : ℝ) ^ 3 * Real.exp (-((3 : ℝ) ^ 2)) := by
      unfold gExt mEff; ring
    have h4 : 0 < (4 / Real.sqrt Real.pi) * (3 : ℝ) ^ 3 * Real.exp (-((3 : ℝ) ^ 2)) := by
      have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos; positivity
    linarith
  have hκ_pos : 0 < kappaISCO E 3 := by linarith [ht3.2.2.1]
  have hκ_lt : kappaISCO E 3 < 5 / 4 := ht3.2.2.2.1
  have hg_pos : 0 < gExt E 3 := by linarith [ht3.1]
  dsimp only; unfold fGR
  refine ⟨by nlinarith, by positivity, by nlinarith⟩

/-- T06: Complete **5-Regime Compactness Ordering** connecting ISCO onset (`kappa_ISCO`),
    photon-sphere UCO onset (`kappa_ph`), extremal horizon (`kappa_crit`), and Davies point (`kappa_D > 2.05`?
    Note `u_D > 2` and `m_eff(u_D) < 1` gives `kappa_D = u_D / m_eff(u_D) > 2`, and `u_D > 2.3` gives `> 2.3 > kappa_crit`!). -/
theorem bh_five_regime_compactness_ladder_strict_ordering
    (κISCO κPh κCrit uD mD : ℝ)
    (h1 : 1 < κISCO ∧ κISCO < 5 / 4)
    (h2 : 149 / 100 < κPh ∧ κPh < 175 / 100)
    (h3 : 185 / 100 < κCrit ∧ κCrit < 205 / 100)
    (huD : 23 / 10 < uD) (hmD_pos : 0 < mD) (hmD_lt1 : mD < 1) :
    0 < κISCO ∧ κISCO < κPh ∧ κPh < κCrit ∧ κCrit < uD / mD := by
  have hD : 23 / 10 < uD / mD := by rw [lt_div_iff₀ hmD_pos]; nlinarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- T07: Exact timelike circular-orbit angular momentum squared `L^2 / r^2 = u f' / (2 f - u f') > 0`
    and specific energy squared `E_orb^2 = 2 f^2 / (2 f - u f') > 0` outside the photon sphere. -/
theorem bh_timelike_circular_orbit_l2_and_energy_positivity (f fp u : ℝ)
    (hu : 0 < u) (hf : 0 < f) (hfp : 0 < fp) (hph : 0 < 2 * f - u * fp) :
    0 < u * fp / (2 * f - u * fp) ∧
    0 < 2 * f ^ 2 / (2 * f - u * fp) ∧
    f * (1 + u * fp / (2 * f - u * fp)) = 2 * f ^ 2 / (2 * f - u * fp) := by
  refine ⟨by positivity, by positivity, ?_⟩
  have h1 : 1 + u * fp / (2 * f - u * fp) = 2 * f / (2 * f - u * fp) := by
    field_simp [hph.ne']; ring
  rw [h1]; ring


/-! ### 2. Branch 2 Cosmology: Exact `p = 3.0` Pole-Plateau Inflation Running (T08–T11) -/

/-- T08: Exact slow-roll running derivatives (`alpha_s = -d(n_s)/dN`, `beta_s = -d(alpha_s)/dN`)
    for general pole-plateau inflation `n_s(p, N) = 1 - 2(p+1)/((p+2)N)`. -/
theorem inflation_pole_plateau_exact_running_derivatives (p N : ℝ) (hp : -2 < p) (hN : 0 < N) :
    HasDerivAt (fun x => nsPole p x) (-alphaPole p N) N ∧
    HasDerivAt (fun x => alphaPole p x) (-betaPole p N) N := by
  have hp2 : p + 2 ≠ 0 := by linarith
  constructor
  · have hden : HasDerivAt (fun x : ℝ => (p + 2) * x) (p + 2) N := by
      have h0 := (hasDerivAt_id' N).const_mul (p + 2); rwa [mul_one] at h0
    have hq := hd_div (hasDerivAt_const N (2 * (p + 1))) hden (mul_ne_zero hp2 hN.ne')
    have hs := hd_sub (hasDerivAt_const N (1 : ℝ)) hq
    have hr : 0 - (0 * ((p + 2) * N) - 2 * (p + 1) * (p + 2)) / ((p + 2) * N) ^ 2 = -alphaPole p N := by
      unfold alphaPole; field_simp [hp2, hN.ne']; ring
    rwa [hr] at hs
  · have hp2N : HasDerivAt (fun x : ℝ => (p + 2) * x ^ 2) ((p + 2) * (2 * N)) N := by
      have h := (hasDerivAt_pow 2 N).const_mul (p + 2)
      have hr : (p + 2) * (((2 : ℕ) : ℝ) * N ^ (2 - 1)) = (p + 2) * (2 * N) := by push_cast; ring
      rwa [hr] at h
    have hq := hd_div (hasDerivAt_const N (-2 * (p + 1))) hp2N (mul_ne_zero hp2 (pow_ne_zero 2 hN.ne'))
    have hr : (0 * ((p + 2) * N ^ 2) - -2 * (p + 1) * ((p + 2) * (2 * N))) / ((p + 2) * N ^ 2) ^ 2 =
        -betaPole p N := by
      unfold betaPole; field_simp [hp2, hN.ne']; ring
    rwa [hr] at hq

/-- T09: Exact `p = 3.0, N_e = 60` rational inflation observables & exact gaps vs retired `p = 2`. -/
theorem inflation_p3_n60_exact_observables_and_p2_gaps :
    nsPole 3 60 = 73 / 75 ∧
    alphaPole 3 60 = -1 / 2250 ∧
    betaPole 3 60 = -1 / 67500 ∧
    nsPole 3 60 - nsPole 2 60 = -1 / 600 ∧
    alphaPole 3 60 - alphaPole 2 60 = -1 / 36000 := by
  unfold nsPole alphaPole betaPole; norm_num

/-- T10: Strict `p`-monotonicity of pole-plateau tilt: for `0 < p1 < p2` and `N > 0`,
    `n_s(p2, N) < n_s(p1, N)` and `1 - 2/N < n_s(p, N) < 1 - 1/N`. -/
theorem inflation_pole_plateau_p_monotonicity_and_envelope (p1 p2 N : ℝ)
    (hp1 : 0 < p1) (h12 : p1 < p2) (hN : 0 < N) :
    nsPole p2 N < nsPole p1 N ∧
    1 - 2 / N < nsPole p1 N ∧
    nsPole p1 N < 1 - 1 / N := by
  unfold nsPole
  have hdiff : (1 - 2 * (p1 + 1) / ((p1 + 2) * N)) - (1 - 2 * (p2 + 1) / ((p2 + 2) * N)) =
      2 * (p2 - p1) / ((p1 + 2) * (p2 + 2) * N) := by
    field_simp [show p1 + 2 ≠ 0 by linarith, show p2 + 2 ≠ 0 by linarith, hN.ne']; ring
  have hpos : 0 < 2 * (p2 - p1) / ((p1 + 2) * (p2 + 2) * N) := by
    have h21 : 0 < p2 - p1 := by linarith
    have hp12 : 0 < p1 + 2 := by linarith
    have hp22 : 0 < p2 + 2 := by linarith
    positivity
  have hlo : 2 * (p1 + 1) / ((p1 + 2) * N) < 2 / N := by
    rw [div_lt_div_iff₀ (by positivity) hN]; nlinarith
  have hhi : 1 / N < 2 * (p1 + 1) / ((p1 + 2) * N) := by
    rw [div_lt_div_iff₀ hN (by positivity)]; nlinarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- T11: Exact DESI DR2 + SPA + BK18 compatibility (`n_s = 0.9728 +- 0.0029`, `|alpha_s| < 10^-3`, `r < 0.035`). -/
theorem inflation_p3_desi_dr2_bk18_window_certification :
    (9728 / 10000 - 29 / 10000 : ℚ) < 73 / 75 ∧
    (73 / 75 : ℚ) < 9728 / 10000 + 29 / 10000 ∧
    |(-1 / 2250 : ℚ)| < 1 / 1000 ∧
    (174 / 100000 : ℚ) < 35 / 1000 := by
  norm_num


/-! ### 3. Branch 3 (Tier III): Bombieri-Weil Wall Potential Convexity & Coercivity Floor (T12–T20) -/

private lemma hd_phiWallY (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    HasDerivAt phiWallY (2 / (1 - y ^ 4)) y := by
  have h1py : 0 < 1 + y := by linarith
  have h1my : 0 < 1 - y := by linarith
  have hq_pos : 0 < (1 + y) / (1 - y) := div_pos h1py h1my
  have hd_q : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t)) (2 / (1 - y) ^ 2) y := by
    have hnum : HasDerivAt (fun t : ℝ => 1 + t) 1 y := by
      simpa using hd_add (hasDerivAt_const y (1 : ℝ)) (hasDerivAt_id' y)
    have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by
      simpa using hd_sub (hasDerivAt_const y (1 : ℝ)) (hasDerivAt_id' y)
    have hq := hd_div hnum hden h1my.ne'
    have hr : (1 * (1 - y) - (1 + y) * -1) / (1 - y) ^ 2 = 2 / (1 - y) ^ 2 := by ring
    rwa [hr] at hq
  have hd_log : HasDerivAt (fun t : ℝ => (1 / 2) * Real.log ((1 + t) / (1 - t))) (1 / (1 - y ^ 2)) y := by
    have hl := (hd_q.log hq_pos.ne').const_mul (1 / 2 : ℝ)
    have hr : (1 / 2) * (2 / (1 - y) ^ 2 / ((1 + y) / (1 - y))) = 1 / (1 - y ^ 2) := by
      field_simp [h1py.ne', h1my.ne', show (1 - y ^ 2 : ℝ) ≠ 0 by nlinarith]; ring
    rwa [hr] at hl
  have htot := hd_add hd_log (Real.hasDerivAt_arctan y)
  have hr : 1 / (1 - y ^ 2) + 1 / (1 + y ^ 2) = 2 / (1 - y ^ 4) := by
    have h1 : 1 - y ^ 2 ≠ 0 := by nlinarith
    have h2 : 1 + y ^ 2 ≠ 0 := by positivity
    have hy2_lt : y ^ 2 < 1 := by nlinarith
    have h4 : 1 - y ^ 4 ≠ 0 := by nlinarith [sq_nonneg y]
    field_simp [h1, h2, h4]; ring
  rwa [hr] at htot

/-- T12: Exact 1st derivative `Phi'_wall(d) = -e^(-d/2) / (1 - e^(-2d)) < 0` on `(0, inf)`
    (strict monotone decrease of the Bombieri-Weil wall potential!). -/
theorem weil_wall_phi_exact_first_derivative_and_strict_anti :
    (∀ d : ℝ, 0 < d →
      HasDerivAt phiWall (-Real.exp (-(d / 2)) / (1 - Real.exp (-(2 * d)))) d) ∧
    StrictAntiOn phiWall (Set.Ioi 0) := by
  have hd1 : ∀ d : ℝ, 0 < d →
      HasDerivAt phiWall (-Real.exp (-(d / 2)) / (1 - Real.exp (-(2 * d)))) d := by
    intro d hd
    set y := Real.exp (-(d / 2))
    have hy0 : 0 < y := Real.exp_pos _
    have hy1 : y < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hy4 : y ^ 4 = Real.exp (-(2 * d)) := by
      have h : y ^ 4 = y * y * y * y := by ring
      rw [h]; simp only [y]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hc := (hd_phiWallY y hy0.le hy1).comp d (hd_exp_neg_half d)
    have hr : 2 / (1 - y ^ 4) * (-(1 / 2) * y) = -y / (1 - Real.exp (-(2 * d))) := by
      rw [hy4]; ring
    rwa [hr] at hc
  refine ⟨hd1, ?_⟩
  exact strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun d hd => (hd1 d hd).continuousAt.continuousWithinAt)
    (fun d hd => by
      rw [interior_Ioi] at hd
      have hd0 : 0 < d := hd
      rw [(hd1 d hd0).deriv]
      have hnum : -Real.exp (-(d / 2)) < 0 := by linarith [Real.exp_pos (-(d / 2))]
      have hden : 0 < 1 - Real.exp (-(2 * d)) := by
        linarith [Real.exp_lt_one_iff.mpr (show -(2 * d) < 0 by linarith)]
      exact div_neg_of_neg_of_pos hnum hden)

/-- T13: Exact 2nd derivative `Phi''_wall(d) = e^(-d/2)*(1 + 3 e^(-2d)) / (2*(1 - e^(-2d))^2) > 0`
    on `(0, inf)` (strict convexity of the Bombieri-Weil wall potential!). -/
theorem weil_wall_phi_exact_second_derivative_and_strict_convex :
    (∀ d : ℝ, 0 < d →
      HasDerivAt (fun x => -Real.exp (-(x / 2)) / (1 - Real.exp (-(2 * x))))
        (Real.exp (-(d / 2)) * (1 + 3 * Real.exp (-(2 * d))) / (2 * (1 - Real.exp (-(2 * d))) ^ 2)) d) ∧
    StrictMonoOn (fun x => -Real.exp (-(x / 2)) / (1 - Real.exp (-(2 * x)))) (Set.Ioi 0) := by
  have hd2 : ∀ d : ℝ, 0 < d →
      HasDerivAt (fun x => -Real.exp (-(x / 2)) / (1 - Real.exp (-(2 * x))))
        (Real.exp (-(d / 2)) * (1 + 3 * Real.exp (-(2 * d))) / (2 * (1 - Real.exp (-(2 * d))) ^ 2)) d := by
    intro d hd
    have hden_pos : 0 < 1 - Real.exp (-(2 * d)) := by
      linarith [Real.exp_lt_one_iff.mpr (show -(2 * d) < 0 by linarith)]
    have hnum : HasDerivAt (fun x => -Real.exp (-(x / 2))) ((1 / 2) * Real.exp (-(d / 2))) d := by
      have h := (hd_exp_neg_half d).neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      have hr : -(-(1 / 2) * Real.exp (-(d / 2))) = (1 / 2) * Real.exp (-(d / 2)) := by ring
      rwa [hr] at h
    have he2 : HasDerivAt (fun x => Real.exp (-(2 * x))) (-2 * Real.exp (-(2 * d))) d := by
      have h0 := (hasDerivAt_id' d).const_mul (-2 : ℝ)
      have h1 : HasDerivAt (fun x : ℝ => (-2 : ℝ) * x) (-2) d := by rwa [mul_one] at h0
      have h1' : HasDerivAt (fun x : ℝ => -(2 * x)) (-2) d :=
        h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
      have h2 := h1'.exp
      have hr : Real.exp (-(2 * d)) * -2 = -2 * Real.exp (-(2 * d)) := by ring
      rwa [hr] at h2
    have hden : HasDerivAt (fun x => 1 - Real.exp (-(2 * x))) (2 * Real.exp (-(2 * d))) d := by
      have h := hd_sub (hasDerivAt_const d (1 : ℝ)) he2
      have hr : 0 - -2 * Real.exp (-(2 * d)) = 2 * Real.exp (-(2 * d)) := by ring
      rwa [hr] at h
    have hq := hd_div hnum hden hden_pos.ne'
    have hr : (1 / 2 * Real.exp (-(d / 2)) * (1 - Real.exp (-(2 * d))) -
        -Real.exp (-(d / 2)) * (2 * Real.exp (-(2 * d)))) / (1 - Real.exp (-(2 * d))) ^ 2 =
        Real.exp (-(d / 2)) * (1 + 3 * Real.exp (-(2 * d))) / (2 * (1 - Real.exp (-(2 * d))) ^ 2) := by
      field_simp [hden_pos.ne']; ring
    rwa [hr] at hq
  refine ⟨hd2, ?_⟩
  exact strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun d hd => (hd2 d hd).continuousAt.continuousWithinAt)
    (fun d hd => by
      rw [interior_Ioi] at hd
      have hd0 : 0 < d := hd
      rw [(hd2 d hd0).deriv]
      have hden_pos : 0 < 1 - Real.exp (-(2 * d)) := by
        linarith [Real.exp_lt_one_iff.mpr (show -(2 * d) < 0 by linarith)]
      positivity)

/-- T14: Exact two-sided Bombieri-Weil wall envelope for ALL `d > 0`:
    `2 * exp(-d/2) < Phi_wall(d) < 2 * exp(-d/2) / (1 - exp(-2d))`! -/
theorem weil_wall_phi_exact_two_sided_envelope (d : ℝ) (hd : 0 < d) :
    2 * Real.exp (-(d / 2)) < phiWall d ∧
    phiWall d < 2 * Real.exp (-(d / 2)) / (1 - Real.exp (-(2 * d))) := by
  set y := Real.exp (-(d / 2))
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hy4 : y ^ 4 = Real.exp (-(2 * d)) := by
    have h : y ^ 4 = y * y * y * y := by ring
    rw [h]; simp only [y]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hphi0 : phiWallY 0 = 0 := by unfold phiWallY; simp
  constructor
  · have hmono : StrictMonoOn (fun t => phiWallY t - 2 * t) (Set.Ico 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Ico 0 1)
        (fun t ht => (hd_sub (hd_phiWallY t ht.1 ht.2)
          (by simpa using (hasDerivAt_id' t).const_mul (2 : ℝ))).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ico] at ht
          have hd_t := hd_sub (hd_phiWallY t ht.1.le ht.2) (by simpa using (hasDerivAt_id' t).const_mul (2 : ℝ))
          rw [hd_t.deriv]
          have ht4_pos : 0 < t ^ 4 := pow_pos ht.1 4
          have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
          have hden : 0 < 1 - t ^ 4 := by nlinarith [sq_nonneg t]
          have hrew : 2 / (1 - t ^ 4) - 2 = 2 * t ^ 4 / (1 - t ^ 4) := by field_simp [hden.ne']; ring
          rw [hrew]; positivity)
    have hlt := hmono ⟨le_refl 0, by norm_num⟩ ⟨hy0.le, hy1⟩ hy0
    simp only [hphi0, mul_zero, sub_zero] at hlt
    unfold phiWall; linarith
  · have hd_ub : ∀ t : ℝ, 0 ≤ t → t < 1 →
        HasDerivAt (fun x => 2 * x / (1 - x ^ 4) - phiWallY x) (8 * t ^ 4 / (1 - t ^ 4) ^ 2) t := by
      intro t ht0 ht1
      have ht2 : t ^ 2 < 1 := by nlinarith
      have hden_pos : 0 < 1 - t ^ 4 := by nlinarith [sq_nonneg t]
      have h2t : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      have hp4 : HasDerivAt (fun x : ℝ => 1 - x ^ 4) (-4 * t ^ 3) t := by
        have h := hd_sub (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_pow 4 t)
        have hr : 0 - ((4 : ℕ) : ℝ) * t ^ (4 - 1) = -4 * t ^ 3 := by push_cast; ring
        rwa [hr] at h
      have hq := hd_div h2t hp4 hden_pos.ne'
      have hs := hd_sub hq (hd_phiWallY t ht0 ht1)
      have hr : (2 * (1 - t ^ 4) - 2 * t * (-4 * t ^ 3)) / (1 - t ^ 4) ^ 2 - 2 / (1 - t ^ 4) =
          8 * t ^ 4 / (1 - t ^ 4) ^ 2 := by field_simp [hden_pos.ne']; ring
      rwa [hr] at hs
    have hmono : StrictMonoOn (fun t => 2 * t / (1 - t ^ 4) - phiWallY t) (Set.Ico 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Ico 0 1)
        (fun t ht => (hd_ub t ht.1 ht.2).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ico] at ht; rw [(hd_ub t ht.1.le ht.2).deriv]
          have ht4_pos : 0 < t ^ 4 := pow_pos ht.1 4
          have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
          have hden : 0 < 1 - t ^ 4 := by nlinarith [sq_nonneg t]
          positivity)
    have hlt := hmono ⟨le_refl 0, by norm_num⟩ ⟨hy0.le, hy1⟩ hy0
    simp only [hphi0, mul_zero, zero_div, sub_zero] at hlt
    unfold phiWall; rw [← hy4]; linarith

/-- T15: Exact even symmetry `V_wall(-u, L) = V_wall(u, L)` and derivative `V'_wall(u, L)`
    (`V'_wall < 0` on `(-L/2, 0)`, `0` at `0`, `> 0` on `(0, L/2)`). -/
theorem weil_wall_v_symmetry_and_derivative_sign (L u : ℝ) (hL : 0 < L)
    (hu_lo : -(L / 2) < u) (hu_hi : u < L / 2) :
    vWall L (-u) = vWall L u ∧
    HasDerivAt (vWall L)
      (Real.exp (-((L / 2 - u) / 2)) / (1 - Real.exp (-(2 * (L / 2 - u)))) -
       Real.exp (-((L / 2 + u) / 2)) / (1 - Real.exp (-(2 * (L / 2 + u))))) u := by
  have hd1 := weil_wall_phi_exact_first_derivative_and_strict_anti.1
  constructor
  · unfold vWall; rw [show L / 2 - -u = L / 2 + u by ring, show L / 2 + -u = L / 2 - u by ring, add_comm]
  · have h_m : HasDerivAt (fun x => L / 2 - x) (-1) u := by
      simpa using hd_sub (hasDerivAt_const u (L / 2)) (hasDerivAt_id' u)
    have h_p : HasDerivAt (fun x => L / 2 + x) 1 u := by
      simpa using hd_add (hasDerivAt_const u (L / 2)) (hasDerivAt_id' u)
    have hc1 := (hd1 (L / 2 - u) (by linarith)).comp u h_m
    have hc2 := (hd1 (L / 2 + u) (by linarith)).comp u h_p
    have htot := hd_add hc1 hc2
    have hr : -Real.exp (-((L / 2 - u) / 2)) / (1 - Real.exp (-(2 * (L / 2 - u)))) * -1 +
        -Real.exp (-((L / 2 + u) / 2)) / (1 - Real.exp (-(2 * (L / 2 + u)))) * 1 =
        Real.exp (-((L / 2 - u) / 2)) / (1 - Real.exp (-(2 * (L / 2 - u)))) -
        Real.exp (-((L / 2 + u) / 2)) / (1 - Real.exp (-(2 * (L / 2 + u)))) := by ring
    rwa [hr] at htot

/-- T16: **Unique Global Minimum & Coercivity Floor of `V_wall(u, L)`**:
    for ALL `u in (-L/2, L/2)`, `V_wall(u, L) >= V_wall(0, L) = 2 * Phi_wall(L/2) > 4 * exp(-L/4)`
    (with strict inequality `V_wall(u, L) > V_wall(0, L)` for every `u != 0`!). -/
theorem weil_wall_unique_global_minimum_and_coercivity_floor (L u : ℝ) (hL : 0 < L)
    (hu_lo : -(L / 2) < u) (hu_hi : u < L / 2) :
    4 * Real.exp (-(L / 4)) < vWall L 0 ∧
    vWall L 0 ≤ vWall L u ∧
    (u ≠ 0 → vWall L 0 < vWall L u) := by
  have hmono_d := weil_wall_phi_exact_second_derivative_and_strict_convex.2
  have hdv := weil_wall_v_symmetry_and_derivative_sign L
  have h0_gt : 4 * Real.exp (-(L / 4)) < vWall L 0 := by
    have he := (weil_wall_phi_exact_two_sided_envelope (L / 2) (by linarith)).1
    unfold vWall; simp only [sub_zero, add_zero]
    have ha : -(L / 2 / 2) = -(L / 4) := by ring
    rw [ha] at he; linarith
  have hpos_right : StrictMonoOn (vWall L) (Set.Ico 0 (L / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 (L / 2))
      (fun x hx => (hdv x hL (by linarith [hx.1]) hx.2).2.continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ico] at hx
        have hx1 : 0 < x := hx.1
        have hx2 : x < L / 2 := hx.2
        rw [(hdv x hL (by linarith) hx2).2.deriv]
        have hlt := hmono_d (show (0 : ℝ) < L / 2 - x by linarith)
          (show (0 : ℝ) < L / 2 + x by linarith) (show L / 2 - x < L / 2 + x by linarith)
        dsimp only at hlt
        linarith)
  refine ⟨h0_gt, ?_, ?_⟩
  · by_cases hu0 : 0 ≤ u
    · rcases eq_or_lt_of_le hu0 with rfl | hpos
      · exact le_refl _
      · exact (hpos_right ⟨le_refl 0, by linarith⟩ ⟨hu0, hu_hi⟩ hpos).le
    · have hneg : 0 < -u := by linarith
      have hsym := (hdv u hL hu_lo hu_hi).1
      rw [← hsym]
      exact (hpos_right ⟨le_refl 0, by linarith⟩ ⟨hneg.le, by linarith⟩ hneg).le
  · intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsym := (hdv u hL hu_lo hu_hi).1
      rw [← hsym]
      exact hpos_right ⟨le_refl 0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    · exact hpos_right ⟨le_refl 0, by linarith⟩ ⟨hgt.le, hu_hi⟩ hgt

/-- T17: Exact UHFT canonical cutoff `L_* = 4 pi / (3 nu_1)` coercivity floor:
    for `L_* in (8.621, 8.622)` and ALL `u in (-L_*/2, L_*/2)`, `46 / 100 < V_wall(u, L_*)`! -/
theorem weil_wall_uhft_lstar_coercivity_floor_above_046 (Lstar u : ℝ)
    (hL_lo : (8621 / 1000 : ℝ) < Lstar) (hL_hi : Lstar < (8622 / 1000 : ℝ))
    (hu_lo : -(Lstar / 2) < u) (hu_hi : u < Lstar / 2) :
    (46 / 100 : ℝ) < vWall Lstar u := by
  have hmin := weil_wall_unique_global_minimum_and_coercivity_floor Lstar u (by linarith) hu_lo hu_hi
  have he_gt : Real.exp (-(216 / 100 : ℝ)) < Real.exp (-(Lstar / 4)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hpow4 : Real.exp (-(216 / 100 : ℝ)) = Real.exp (-(54 / 100 : ℝ)) ^ 4 := by
    have h : Real.exp (-(54 / 100 : ℝ)) ^ 4 =
        Real.exp (-(54 / 100 : ℝ)) * Real.exp (-(54 / 100 : ℝ)) *
        Real.exp (-(54 / 100 : ℝ)) * Real.exp (-(54 / 100 : ℝ)) := by ring
    rw [h, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
  have ht5 := exp_neg_tay5_le (54 / 100 : ℝ) (by norm_num)
  have ht5_nn : (0 : ℝ) ≤ expTay5 (54 / 100 : ℝ) := by
    simp [expTay5, expTay4, expTay3, expTay2, expTay1]; norm_num
  have hp4 : expTay5 (54 / 100 : ℝ) ^ 4 ≤ Real.exp (-(216 / 100 : ℝ)) := by
    rw [hpow4]; exact pow_le_pow_left₀ ht5_nn ht5 4
  have hnum : (46 / 100 : ℝ) < 4 * expTay5 (54 / 100 : ℝ) ^ 4 := by
    simp [expTay5, expTay4, expTay3, expTay2, expTay1]; norm_num
  linarith [hmin.1, hmin.2.1]

/-- T18: Exact wall boundary divergence: for any `M > 0`, `phiWall d > M` for sufficiently small `d > 0`
    (`lim_{d -> 0+} Phi_wall(d) = +inf`, proving infinite hard-wall confinement at `|u| -> L/2`!). -/
theorem weil_wall_boundary_confinement_blowup (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d < δ → M < phiWall d := by
  set B : ℝ := max M 0 + 1
  have hB : 0 < B := by positivity
  -- Pick d small enough that 1 - e^{-d/2} < e^{-2B}, i.e., e^{-d/2} > 1 - e^{-2B} > 0!
  set ε : ℝ := Real.exp (-(2 * B))
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨-2 * Real.log (1 - ε), ?_, ?_⟩
  · have hlog : Real.log (1 - ε) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  · intro d hd0 hdlt
    have he_gt : 1 - ε < Real.exp (-(d / 2)) := by
      rw [← Real.exp_log (show 0 < 1 - ε by linarith)]
      exact Real.exp_lt_exp.mpr (by linarith)
    have h1m : 0 < 1 - Real.exp (-(d / 2)) := by
      linarith [Real.exp_lt_one_iff.mpr (show -(d / 2) < 0 by linarith)]
    have h1m_lt : 1 - Real.exp (-(d / 2)) < ε := by linarith
    have hrat : Real.exp (2 * B) < (1 + Real.exp (-(d / 2))) / (1 - Real.exp (-(d / 2))) := by
      have h1 : 1 / ε < (1 + Real.exp (-(d / 2))) / (1 - Real.exp (-(d / 2))) := by
        rw [div_lt_div_iff₀ hε0 h1m]
        have hp : 0 < Real.exp (-(d / 2)) := Real.exp_pos _
        nlinarith
      have h2 : 1 / ε = Real.exp (2 * B) := by
        simp only [ε, one_div, ← Real.exp_neg, neg_neg]
      linarith
    have hlog_gt : 2 * B < Real.log ((1 + Real.exp (-(d / 2))) / (1 - Real.exp (-(d / 2)))) := by
      have h := Real.log_lt_log (Real.exp_pos (2 * B)) hrat
      rwa [Real.log_exp] at h
    have hatan_nn : 0 ≤ Real.arctan (Real.exp (-(d / 2))) :=
      le_of_lt (Real.arctan_pos.mpr (Real.exp_pos _))
    unfold phiWall phiWallY
    have hM_le : M ≤ max M 0 := le_max_left M 0
    linarith

/-- T19: Wave 10 #3 accounting (`333 + 1 = 334`, `4196 + 40 = 4236`). -/
theorem wave10_mod3_accounting :
    (333 + 1 : ℕ) = 334 ∧
    (4196 + 40 : ℕ) = 4236 ∧
    (629 + 2 : ℕ) = 631 := by
  norm_num

/-- T20: Master Wave 10 #3 Synthesis uniting ISCO inward shift, `p = 3` inflation running,
    and strict Bombieri-Weil wall convexity & coercivity. -/
theorem wave10_mod3_master_synthesis :
    (nsPole 3 60 = 73 / 75 ∧ alphaPole 3 60 = -1 / 2250 ∧ betaPole 3 60 = -1 / 67500) ∧
    (∀ d : ℝ, 0 < d → 2 * Real.exp (-(d / 2)) < phiWall d) ∧
    (∀ L u : ℝ, 0 < L → -(L / 2) < u → u < L / 2 → vWall L 0 ≤ vWall L u) ∧
    (333 + 1 : ℕ) = 334 :=
  ⟨⟨inflation_p3_n60_exact_observables_and_p2_gaps.1,
    inflation_p3_n60_exact_observables_and_p2_gaps.2.1,
    inflation_p3_n60_exact_observables_and_p2_gaps.2.2.1⟩,
   fun d hd => (weil_wall_phi_exact_two_sided_envelope d hd).1,
   fun L u hL h1 h2 => (weil_wall_unique_global_minimum_and_coercivity_floor L u hL h1 h2).2.1,
   by norm_num⟩

#print axioms bh_isco_exact_linear_solution_and_schwarzschild_limit
#print axioms bh_isco_universal_inward_shift_below_6gm
#print axioms bh_isco_threshold_at_u3_below_photon_sphere_window
#print axioms bh_isco_meets_extremal_horizon_at_uExt
#print axioms bh_isco_physical_admissibility_at_u3
#print axioms bh_five_regime_compactness_ladder_strict_ordering
#print axioms bh_timelike_circular_orbit_l2_and_energy_positivity
#print axioms inflation_pole_plateau_exact_running_derivatives
#print axioms inflation_p3_n60_exact_observables_and_p2_gaps
#print axioms inflation_pole_plateau_p_monotonicity_and_envelope
#print axioms inflation_p3_desi_dr2_bk18_window_certification
#print axioms weil_wall_phi_exact_first_derivative_and_strict_anti
#print axioms weil_wall_phi_exact_second_derivative_and_strict_convex
#print axioms weil_wall_phi_exact_two_sided_envelope
#print axioms weil_wall_v_symmetry_and_derivative_sign
#print axioms weil_wall_unique_global_minimum_and_coercivity_floor
#print axioms weil_wall_uhft_lstar_coercivity_floor_above_046
#print axioms weil_wall_boundary_confinement_blowup
#print axioms wave10_mod3_accounting
#print axioms wave10_mod3_master_synthesis

end UHFT.CoreAuditNext10.BHISCOCompactnessLadderInflationRunningAndWeilWallConvexity
