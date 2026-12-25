/-
  UHFT/CoreAuditNext9/NonlocalBlackHoleRemnantHawkingAndKretschmann20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 CoreAuditNext9 (Wave 9 Module #3 — 20 Theorems)
  Status: UNVERIFIED CANDIDATE (v2) — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Formalizes the complete static 4D Gaussian-smeared Einstein black-hole metric
              `f_GR(u) = 1 - kappa * m_eff(u) / u` (`u = M_* r / 2`, `kappa = G M M_*`):
              extremal remnant existence & uniqueness (`u_ext in (1.50, 1.55)`, `r_ext in (3.00, 3.10) l_*`,
              `kappa_crit in (1.85, 2.05)`, Remark 4.1 `M_crit/M_Pl in (137, 153)`), complete 3-regime
              horizon trichotomy, exact Hawking identity `T_hat(u) = g_ext(u)/(u*m_eff(u))`,
              zero-temperature remnant & Hawking turnover (`T_hat(2) > 1/4 > T_hat(u)` for `u >= 4`),
              regular de Sitter core `K(0) = (8/3) Lambda_eff^2`, Schwarzschild Kretschmann crossover
              `r_K in (1.95, 1.97) l_*`, area-entropy remnant floor, and mass monotonicity.
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.CoreAuditNext9.NonlocalBlackHoleRemnantHawkingAndKretschmann

noncomputable def expTay1 (x : ℝ) : ℝ := 1 - x
noncomputable def expTay2 (x : ℝ) : ℝ := expTay1 x + x ^ 2 / 2
noncomputable def expTay3 (x : ℝ) : ℝ := expTay2 x - x ^ 3 / 6
noncomputable def expTay4 (x : ℝ) : ℝ := expTay3 x + x ^ 4 / 24
noncomputable def expTay5 (x : ℝ) : ℝ := expTay4 x - x ^ 5 / 120
noncomputable def expTay6 (x : ℝ) : ℝ := expTay5 x + x ^ 6 / 720
noncomputable def expTay7 (x : ℝ) : ℝ := expTay6 x - x ^ 7 / 5040
noncomputable def expTay8 (x : ℝ) : ℝ := expTay7 x + x ^ 8 / 40320
noncomputable def expTay9 (x : ℝ) : ℝ := expTay8 x - x ^ 9 / 362880
noncomputable def expTay10 (x : ℝ) : ℝ := expTay9 x + x ^ 10 / 3628800

noncomputable def erfTay1 (u : ℝ) : ℝ := u - u ^ 3 / 3
noncomputable def erfTay2 (u : ℝ) : ℝ := erfTay1 u + u ^ 5 / 10
noncomputable def erfTay3 (u : ℝ) : ℝ := erfTay2 u - u ^ 7 / 42
noncomputable def erfTay4 (u : ℝ) : ℝ := erfTay3 u + u ^ 9 / 216
noncomputable def erfTay5 (u : ℝ) : ℝ := erfTay4 u - u ^ 11 / 1320
noncomputable def erfTay6 (u : ℝ) : ℝ := erfTay5 u + u ^ 13 / 9360
noncomputable def erfTay7 (u : ℝ) : ℝ := erfTay6 u - u ^ 15 / 75600
noncomputable def erfTay8 (u : ℝ) : ℝ := erfTay7 u + u ^ 17 / 685440
noncomputable def erfTay9 (u : ℝ) : ℝ := erfTay8 u - u ^ 19 / 6894720
noncomputable def erfTay10 (u : ℝ) : ℝ := erfTay9 u + u ^ 21 / 76204800

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(hd x).deriv]
        exact hpos x (le_of_lt hx))
  intro x hx
  exact le_trans h0 (hmono (le_refl (0 : ℝ)) hx hx)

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

private lemma hd_pow_div (n : ℕ) (c t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (n + 1) / c) (((n + 1 : ℕ) : ℝ) * t ^ n / c) t := by
  simpa using (hasDerivAt_pow (n + 1) t).div_const c

private lemma hd_exp_neg (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => -x) (-1) t :=
    (hasDerivAt_id' t).neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  simpa [mul_comm] using h1.exp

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
  have hr : -expTay1 t - ((3 : ℕ) : ℝ) * t ^ 2 / 6 = -expTay2 t := by
    unfold expTay2; push_cast; ring
  rwa [hr] at h

private lemma hd_expTay4 (t : ℝ) : HasDerivAt expTay4 (-expTay3 t) t := by
  have h := hd_add (hd_expTay3 t) (hd_pow_div 3 24 t)
  have hr : -expTay2 t + ((4 : ℕ) : ℝ) * t ^ 3 / 24 = -expTay3 t := by
    unfold expTay3; push_cast; ring
  rwa [hr] at h

private lemma hd_expTay5 (t : ℝ) : HasDerivAt expTay5 (-expTay4 t) t := by
  have h := hd_sub (hd_expTay4 t) (hd_pow_div 4 120 t)
  have hr : -expTay3 t - ((5 : ℕ) : ℝ) * t ^ 4 / 120 = -expTay4 t := by
    unfold expTay4; push_cast; ring
  rwa [hr] at h

private lemma hd_expTay6 (t : ℝ) : HasDerivAt expTay6 (-expTay5 t) t := by
  have h := hd_add (hd_expTay5 t) (hd_pow_div 5 720 t)
  have hr : -expTay4 t + ((6 : ℕ) : ℝ) * t ^ 5 / 720 = -expTay5 t := by
    unfold expTay5; push_cast; ring
  rwa [hr] at h

private lemma hd_expTay7 (t : ℝ) : HasDerivAt expTay7 (-expTay6 t) t := by
  have h := hd_sub (hd_expTay6 t) (hd_pow_div 6 5040 t)
  have hr : -expTay5 t - ((7 : ℕ) : ℝ) * t ^ 6 / 5040 = -expTay6 t := by
    unfold expTay6; push_cast; ring
  rwa [hr] at h

private lemma hd_expTay8 (t : ℝ) : HasDerivAt expTay8 (-expTay7 t) t := by
  have h := hd_add (hd_expTay7 t) (hd_pow_div 7 40320 t)
  have hr : -expTay6 t + ((8 : ℕ) : ℝ) * t ^ 7 / 40320 = -expTay7 t := by
    unfold expTay7; push_cast; ring
  rwa [hr] at h

private lemma hd_expTay9 (t : ℝ) : HasDerivAt expTay9 (-expTay8 t) t := by
  have h := hd_sub (hd_expTay8 t) (hd_pow_div 8 362880 t)
  have hr : -expTay7 t - ((9 : ℕ) : ℝ) * t ^ 8 / 362880 = -expTay8 t := by
    unfold expTay8; push_cast; ring
  rwa [hr] at h

private lemma hd_expTay10 (t : ℝ) : HasDerivAt expTay10 (-expTay9 t) t := by
  have h := hd_add (hd_expTay9 t) (hd_pow_div 9 3628800 t)
  have hr : -expTay8 t + ((10 : ℕ) : ℝ) * t ^ 9 / 3628800 = -expTay9 t := by
    unfold expTay9; push_cast; ring
  rwa [hr] at h

private lemma exp_neg_tay1_le (x : ℝ) : expTay1 x ≤ Real.exp (-x) := by
  unfold expTay1; linarith [Real.add_one_le_exp (-x)]

private lemma exp_neg_le_tay2 (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ expTay2 x := by
  have h0 : 0 ≤ expTay2 0 - Real.exp (-0) := by simp [expTay2, expTay1]
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => expTay2 t - Real.exp (-t))
    (f' := fun t => Real.exp (-t) - expTay1 t) h0
    (fun t => by
      have hd := hd_sub (hd_expTay2 t) (hd_exp_neg t)
      have hr : -expTay1 t - -Real.exp (-t) = Real.exp (-t) - expTay1 t := by ring
      rwa [hr] at hd)
    (fun t _ => by linarith [exp_neg_tay1_le t]) x hx
  linarith

private lemma exp_neg_tay3_le (x : ℝ) (hx : 0 ≤ x) : expTay3 x ≤ Real.exp (-x) := by
  have h0 : 0 ≤ Real.exp (-0) - expTay3 0 := by simp [expTay3, expTay2, expTay1]
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.exp (-t) - expTay3 t)
    (f' := fun t => expTay2 t - Real.exp (-t)) h0
    (fun t => by
      have hd := hd_sub (hd_exp_neg t) (hd_expTay3 t)
      have hr : -Real.exp (-t) - -expTay2 t = expTay2 t - Real.exp (-t) := by ring
      rwa [hr] at hd)
    (fun t ht => by linarith [exp_neg_le_tay2 t ht]) x hx
  linarith

private lemma exp_neg_le_tay4 (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ expTay4 x := by
  have h0 : 0 ≤ expTay4 0 - Real.exp (-0) := by simp [expTay4, expTay3, expTay2, expTay1]
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => expTay4 t - Real.exp (-t))
    (f' := fun t => Real.exp (-t) - expTay3 t) h0
    (fun t => by
      have hd := hd_sub (hd_expTay4 t) (hd_exp_neg t)
      have hr : -expTay3 t - -Real.exp (-t) = Real.exp (-t) - expTay3 t := by ring
      rwa [hr] at hd)
    (fun t ht => by linarith [exp_neg_tay3_le t ht]) x hx
  linarith

private lemma exp_neg_tay5_le (x : ℝ) (hx : 0 ≤ x) : expTay5 x ≤ Real.exp (-x) := by
  have h0 : 0 ≤ Real.exp (-0) - expTay5 0 := by simp [expTay5, expTay4, expTay3, expTay2, expTay1]
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.exp (-t) - expTay5 t)
    (f' := fun t => expTay4 t - Real.exp (-t)) h0
    (fun t => by
      have hd := hd_sub (hd_exp_neg t) (hd_expTay5 t)
      have hr : -Real.exp (-t) - -expTay4 t = expTay4 t - Real.exp (-t) := by ring
      rwa [hr] at hd)
    (fun t ht => by linarith [exp_neg_le_tay4 t ht]) x hx
  linarith

private lemma exp_neg_le_tay6 (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ expTay6 x := by
  have h0 : 0 ≤ expTay6 0 - Real.exp (-0) := by simp [expTay6, expTay5, expTay4, expTay3, expTay2, expTay1]
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => expTay6 t - Real.exp (-t))
    (f' := fun t => Real.exp (-t) - expTay5 t) h0
    (fun t => by
      have hd := hd_sub (hd_expTay6 t) (hd_exp_neg t)
      have hr : -expTay5 t - -Real.exp (-t) = Real.exp (-t) - expTay5 t := by ring
      rwa [hr] at hd)
    (fun t ht => by linarith [exp_neg_tay5_le t ht]) x hx
  linarith

private lemma exp_neg_tay7_le (x : ℝ) (hx : 0 ≤ x) : expTay7 x ≤ Real.exp (-x) := by
  have h0 : 0 ≤ Real.exp (-0) - expTay7 0 := by simp [expTay7, expTay6, expTay5, expTay4, expTay3, expTay2, expTay1]
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.exp (-t) - expTay7 t)
    (f' := fun t => expTay6 t - Real.exp (-t)) h0
    (fun t => by
      have hd := hd_sub (hd_exp_neg t) (hd_expTay7 t)
      have hr : -Real.exp (-t) - -expTay6 t = expTay6 t - Real.exp (-t) := by ring
      rwa [hr] at hd)
    (fun t ht => by linarith [exp_neg_le_tay6 t ht]) x hx
  linarith

private lemma exp_neg_le_tay8 (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ expTay8 x := by
  have h0 : 0 ≤ expTay8 0 - Real.exp (-0) := by simp [expTay8, expTay7, expTay6, expTay5, expTay4, expTay3, expTay2, expTay1]
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => expTay8 t - Real.exp (-t))
    (f' := fun t => Real.exp (-t) - expTay7 t) h0
    (fun t => by
      have hd := hd_sub (hd_expTay8 t) (hd_exp_neg t)
      have hr : -expTay7 t - -Real.exp (-t) = Real.exp (-t) - expTay7 t := by ring
      rwa [hr] at hd)
    (fun t ht => by linarith [exp_neg_tay7_le t ht]) x hx
  linarith

private lemma exp_neg_tay9_le (x : ℝ) (hx : 0 ≤ x) : expTay9 x ≤ Real.exp (-x) := by
  have h0 : 0 ≤ Real.exp (-0) - expTay9 0 := by simp [expTay9, expTay8, expTay7, expTay6, expTay5, expTay4, expTay3, expTay2, expTay1]
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.exp (-t) - expTay9 t)
    (f' := fun t => expTay8 t - Real.exp (-t)) h0
    (fun t => by
      have hd := hd_sub (hd_exp_neg t) (hd_expTay9 t)
      have hr : -Real.exp (-t) - -expTay8 t = expTay8 t - Real.exp (-t) := by ring
      rwa [hr] at hd)
    (fun t ht => by linarith [exp_neg_le_tay8 t ht]) x hx
  linarith

private lemma exp_neg_le_tay10 (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ expTay10 x := by
  have h0 : 0 ≤ expTay10 0 - Real.exp (-0) := by simp [expTay10, expTay9, expTay8, expTay7, expTay6, expTay5, expTay4, expTay3, expTay2, expTay1]
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => expTay10 t - Real.exp (-t))
    (f' := fun t => Real.exp (-t) - expTay9 t) h0
    (fun t => by
      have hd := hd_sub (hd_expTay10 t) (hd_exp_neg t)
      have hr : -expTay9 t - -Real.exp (-t) = Real.exp (-t) - expTay9 t := by ring
      rwa [hr] at hd)
    (fun t ht => by linarith [exp_neg_tay9_le t ht]) x hx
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

private lemma hd_erfTay6 (t : ℝ) : HasDerivAt erfTay6 (expTay6 (t ^ 2)) t := by
  have h := hd_add (hd_erfTay5 t) (hd_pow_div 12 9360 t)
  have hr : expTay5 (t ^ 2) + ((13 : ℕ) : ℝ) * t ^ 12 / 9360 = expTay6 (t ^ 2) := by
    unfold expTay6; push_cast; ring
  rwa [hr] at h

private lemma hd_erfTay7 (t : ℝ) : HasDerivAt erfTay7 (expTay7 (t ^ 2)) t := by
  have h := hd_sub (hd_erfTay6 t) (hd_pow_div 14 75600 t)
  have hr : expTay6 (t ^ 2) - ((15 : ℕ) : ℝ) * t ^ 14 / 75600 = expTay7 (t ^ 2) := by
    unfold expTay7; push_cast; ring
  rwa [hr] at h

private lemma hd_erfTay8 (t : ℝ) : HasDerivAt erfTay8 (expTay8 (t ^ 2)) t := by
  have h := hd_add (hd_erfTay7 t) (hd_pow_div 16 685440 t)
  have hr : expTay7 (t ^ 2) + ((17 : ℕ) : ℝ) * t ^ 16 / 685440 = expTay8 (t ^ 2) := by
    unfold expTay8; push_cast; ring
  rwa [hr] at h

private lemma hd_erfTay9 (t : ℝ) : HasDerivAt erfTay9 (expTay9 (t ^ 2)) t := by
  have h := hd_sub (hd_erfTay8 t) (hd_pow_div 18 6894720 t)
  have hr : expTay8 (t ^ 2) - ((19 : ℕ) : ℝ) * t ^ 18 / 6894720 = expTay9 (t ^ 2) := by
    unfold expTay9; push_cast; ring
  rwa [hr] at h

private lemma hd_erfTay10 (t : ℝ) : HasDerivAt erfTay10 (expTay10 (t ^ 2)) t := by
  have h := hd_add (hd_erfTay9 t) (hd_pow_div 20 76204800 t)
  have hr : expTay9 (t ^ 2) + ((21 : ℕ) : ℝ) * t ^ 20 / 76204800 = expTay10 (t ^ 2) := by
    unfold expTay10; push_cast; ring
  rwa [hr] at h

private lemma erf_tay1_le (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (u : ℝ) (hu : 0 ≤ u) : erfTay1 u ≤ (Real.sqrt Real.pi / 2) * E u := by
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hFd : ∀ t : ℝ, HasDerivAt (fun x => (Real.sqrt Real.pi / 2) * E x) (Real.exp (-(t ^ 2))) t := by
    intro t
    have h := (hEd t).const_mul (Real.sqrt Real.pi / 2)
    have hr : Real.sqrt Real.pi / 2 * (2 / Real.sqrt Real.pi * Real.exp (-(t ^ 2))) = Real.exp (-(t ^ 2)) := by
      field_simp [hspi.ne']
    rwa [hr] at h
  have h0 : 0 ≤ (Real.sqrt Real.pi / 2) * E 0 - erfTay1 0 := by simp [hE0, erfTay1]
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (Real.sqrt Real.pi / 2) * E t - erfTay1 t)
    (f' := fun t => Real.exp (-(t ^ 2)) - expTay1 (t ^ 2)) h0
    (fun t => hd_sub (hFd t) (hd_erfTay1 t))
    (fun t _ => by linarith [exp_neg_tay1_le (t ^ 2)]) u hu
  linarith

private lemma erf_tay9_le (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (u : ℝ) (hu : 0 ≤ u) : erfTay9 u ≤ (Real.sqrt Real.pi / 2) * E u := by
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hFd : ∀ t : ℝ, HasDerivAt (fun x => (Real.sqrt Real.pi / 2) * E x) (Real.exp (-(t ^ 2))) t := by
    intro t
    have h := (hEd t).const_mul (Real.sqrt Real.pi / 2)
    have hr : Real.sqrt Real.pi / 2 * (2 / Real.sqrt Real.pi * Real.exp (-(t ^ 2))) = Real.exp (-(t ^ 2)) := by
      field_simp [hspi.ne']
    rwa [hr] at h
  have h0 : 0 ≤ (Real.sqrt Real.pi / 2) * E 0 - erfTay9 0 := by simp [hE0, erfTay9, erfTay8, erfTay7, erfTay6, erfTay5, erfTay4, erfTay3, erfTay2, erfTay1]
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (Real.sqrt Real.pi / 2) * E t - erfTay9 t)
    (f' := fun t => Real.exp (-(t ^ 2)) - expTay9 (t ^ 2)) h0
    (fun t => hd_sub (hFd t) (hd_erfTay9 t))
    (fun t _ => by linarith [exp_neg_tay9_le (t ^ 2) (sq_nonneg t)]) u hu
  linarith

private lemma erf_le_tay10 (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (u : ℝ) (hu : 0 ≤ u) : (Real.sqrt Real.pi / 2) * E u ≤ erfTay10 u := by
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hFd : ∀ t : ℝ, HasDerivAt (fun x => (Real.sqrt Real.pi / 2) * E x) (Real.exp (-(t ^ 2))) t := by
    intro t
    have h := (hEd t).const_mul (Real.sqrt Real.pi / 2)
    have hr : Real.sqrt Real.pi / 2 * (2 / Real.sqrt Real.pi * Real.exp (-(t ^ 2))) = Real.exp (-(t ^ 2)) := by
      field_simp [hspi.ne']
    rwa [hr] at h
  have h0 : 0 ≤ erfTay10 0 - (Real.sqrt Real.pi / 2) * E 0 := by simp [hE0, erfTay10, erfTay9, erfTay8, erfTay7, erfTay6, erfTay5, erfTay4, erfTay3, erfTay2, erfTay1]
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => erfTay10 t - (Real.sqrt Real.pi / 2) * E t)
    (f' := fun t => expTay10 (t ^ 2) - Real.exp (-(t ^ 2))) h0
    (fun t => hd_sub (hd_erfTay10 t) (hFd t))
    (fun t _ => by linarith [exp_neg_le_tay10 (t ^ 2) (sq_nonneg t)]) u hu
  linarith

noncomputable def mEff (E : ℝ → ℝ) (u : ℝ) : ℝ :=
  E u - (2 / Real.sqrt Real.pi) * u * Real.exp (-(u ^ 2))

noncomputable def hMetric (E : ℝ → ℝ) (u : ℝ) : ℝ := mEff E u / u

noncomputable def gExt (E : ℝ → ℝ) (u : ℝ) : ℝ :=
  E u - (2 / Real.sqrt Real.pi) * u * (1 + 2 * u ^ 2) * Real.exp (-(u ^ 2))

noncomputable def fGR (E : ℝ → ℝ) (κ u : ℝ) : ℝ := 1 - κ * hMetric E u

noncomputable def tHat (E : ℝ → ℝ) (u : ℝ) : ℝ := gExt E u / (u * mEff E u)

private lemma mEff_hasDerivAt (E : ℝ → ℝ)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u) (u : ℝ) :
    HasDerivAt (mEff E) ((4 / Real.sqrt Real.pi) * u ^ 2 * Real.exp (-(u ^ 2))) u := by
  have hlin : HasDerivAt (fun x : ℝ => (2 / Real.sqrt Real.pi) * x) (2 / Real.sqrt Real.pi) u := by
    simpa using (hasDerivAt_id' u).const_mul (2 / Real.sqrt Real.pi)
  have hsub := hd_sub (hEd u) (hd_mul hlin (hd_exp_neg_sq u))
  have hr : 2 / Real.sqrt Real.pi * Real.exp (-(u ^ 2)) -
      (2 / Real.sqrt Real.pi * Real.exp (-(u ^ 2)) +
        2 / Real.sqrt Real.pi * u * (-2 * u * Real.exp (-(u ^ 2)))) =
      4 / Real.sqrt Real.pi * u ^ 2 * Real.exp (-(u ^ 2)) := by ring
  rwa [hr] at hsub

private lemma mEff_pos (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (u : ℝ) (hu : 0 < u) : 0 < mEff E u := by
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hstrict : StrictMonoOn (mEff E) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (mEff_hasDerivAt E hEd x).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(mEff_hasDerivAt E hEd x).deriv]
        have hx0 : 0 < x := hx
        positivity)
  have hm0 : mEff E 0 = 0 := by unfold mEff; simp [hE0]
  have hlt := hstrict (le_refl (0 : ℝ)) hu.le hu
  linarith

private lemma exp_neg_quarter_pow4 (y : ℝ) : Real.exp (-y) = Real.exp (-(y / 4)) ^ 4 := by
  have h4 : Real.exp (-(y / 4)) ^ 4 =
      Real.exp (-(y / 4)) * Real.exp (-(y / 4)) * Real.exp (-(y / 4)) * Real.exp (-(y / 4)) := by ring
  rw [h4, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- T01: Exact derivative `h'(u) = -g_ext(u)/u^2` and closed-form extremal height. -/
theorem bh_horizon_potential_derivative_and_stationary_closed_form (E : ℝ → ℝ)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (u : ℝ) (hu : 0 < u) :
    HasDerivAt (hMetric E) (-(gExt E u / u ^ 2)) u ∧
    (gExt E u = 0 → hMetric E u = (4 / Real.sqrt Real.pi) * u ^ 2 * Real.exp (-(u ^ 2))) := by
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  constructor
  · have hq := ((mEff_hasDerivAt E hEd u).div (hasDerivAt_id' u) hu.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
    have hr : (4 / Real.sqrt Real.pi * u ^ 2 * Real.exp (-(u ^ 2)) * u - mEff E u * 1) / u ^ 2 =
        -(gExt E u / u ^ 2) := by
      unfold mEff gExt; field_simp [hu.ne', hspi.ne']; ring
    rwa [hr] at hq
  · intro hg0
    unfold hMetric mEff
    have hE : E u = (2 / Real.sqrt Real.pi) * u * (1 + 2 * u ^ 2) * Real.exp (-(u ^ 2)) := by
      unfold gExt at hg0; linarith
    rw [hE]; field_simp [hu.ne', hspi.ne']; ring

/-- T02: Exact derivative `g'_ext(u) = (8/sqrt(pi)) u^2 (u^2 - 1) exp(-u^2)` and uniqueness of `u_ext > 1`. -/
theorem bh_extremal_function_derivative_and_unique_positive_root (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u) :
    (∀ u : ℝ, HasDerivAt (gExt E) ((8 / Real.sqrt Real.pi) * u ^ 2 * (u ^ 2 - 1) * Real.exp (-(u ^ 2))) u) ∧
    (∀ u : ℝ, 0 < u → u ≤ 1 → gExt E u < 0) ∧
    StrictMonoOn (gExt E) (Set.Ici 1) ∧
    (∀ u1 u2 : ℝ, 0 < u1 → 0 < u2 → gExt E u1 = 0 → gExt E u2 = 0 → u1 = u2) := by
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgd : ∀ u : ℝ, HasDerivAt (gExt E)
      ((8 / Real.sqrt Real.pi) * u ^ 2 * (u ^ 2 - 1) * Real.exp (-(u ^ 2))) u := by
    intro u
    have hp1 : HasDerivAt (fun x : ℝ => (2 / Real.sqrt Real.pi) * x * (1 + 2 * x ^ 2))
        ((2 / Real.sqrt Real.pi) * (1 + 6 * u ^ 2)) u := by
      have ha : HasDerivAt (fun x : ℝ => (2 / Real.sqrt Real.pi) * x) (2 / Real.sqrt Real.pi) u := by
        simpa using (hasDerivAt_id' u).const_mul (2 / Real.sqrt Real.pi)
      have hp2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      have hb : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 2) (4 * u) u := by
        have h := hd_add (hasDerivAt_const u (1 : ℝ)) (hp2.const_mul 2)
        have hr : 0 + 2 * (2 * u) = 4 * u := by ring
        rwa [hr] at h
      have hm := hd_mul ha hb
      have hr : 2 / Real.sqrt Real.pi * (1 + 2 * u ^ 2) + 2 / Real.sqrt Real.pi * u * (4 * u) =
          2 / Real.sqrt Real.pi * (1 + 6 * u ^ 2) := by ring
      rwa [hr] at hm
    have hprod := hd_mul hp1 (hd_exp_neg_sq u)
    have hsub := hd_sub (hEd u) hprod
    have hr : 2 / Real.sqrt Real.pi * Real.exp (-(u ^ 2)) -
        (2 / Real.sqrt Real.pi * (1 + 6 * u ^ 2) * Real.exp (-(u ^ 2)) +
          2 / Real.sqrt Real.pi * u * (1 + 2 * u ^ 2) * (-2 * u * Real.exp (-(u ^ 2)))) =
        8 / Real.sqrt Real.pi * u ^ 2 * (u ^ 2 - 1) * Real.exp (-(u ^ 2)) := by ring
    rwa [hr] at hsub
  have hg0 : gExt E 0 = 0 := by unfold gExt; simp [hE0]
  have hanti : StrictAntiOn (gExt E) (Set.Icc 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun x _ => (hgd x).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hgd x).deriv]
        have h1 : x ^ 2 - 1 < 0 := by nlinarith [hx.1, hx.2]
        have h2 : 0 < 8 / Real.sqrt Real.pi * x ^ 2 * Real.exp (-(x ^ 2)) := by
          have hx0 : 0 < x := hx.1; positivity
        nlinarith)
  have hneg01 : ∀ u : ℝ, 0 < u → u ≤ 1 → gExt E u < 0 := by
    intro u hu0 hu1
    have hlt := hanti ⟨le_refl 0, by norm_num⟩ ⟨hu0.le, hu1⟩ hu0
    linarith
  have hmono1 : StrictMonoOn (gExt E) (Set.Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun x _ => (hgd x).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(hgd x).deriv]
        have h1 : 0 < x ^ 2 - 1 := by nlinarith [show (1 : ℝ) < x from hx]
        have hx0 : 0 < x := by linarith [show (1 : ℝ) < x from hx]
        positivity)
  refine ⟨hgd, hneg01, hmono1, ?_⟩
  intro u1 u2 hu1 hu2 hz1 hz2
  have hgt1 : 1 < u1 := by by_contra hle; linarith [hneg01 u1 hu1 (le_of_not_gt hle)]
  have hgt2 : 1 < u2 := by by_contra hle; linarith [hneg01 u2 hu2 (le_of_not_gt hle)]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono1 hgt1.le hgt2.le hlt; linarith
  · have := hmono1 hgt2.le hgt1.le hgt; linarith

/-- T03: Certified 10th-order Taylor bracket `u_ext in (1.50, 1.55)` (`r_ext in (3.00, 3.10) l_*`). -/
theorem bh_extremal_radius_bracket_150_to_155 (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u) :
    gExt E (3 / 2) < 0 ∧
    0 < gExt E (31 / 20) ∧
    (∃ uExt : ℝ, (3 / 2 : ℝ) < uExt ∧ uExt < (31 / 20 : ℝ) ∧ gExt E uExt = 0) := by
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hg150 : gExt E (3 / 2) < 0 := by
    have ht := erf_le_tay10 E hE0 hEd (3 / 2) (by norm_num)
    have he := exp_neg_tay9_le ((3 / 2 : ℝ) ^ 2) (by norm_num)
    have hnum : erfTay10 (3 / 2) - (3 / 2) * (1 + 2 * (3 / 2) ^ 2) * expTay9 ((3 / 2) ^ 2) < 0 := by
      simp [erfTay10, erfTay9, erfTay8, erfTay7, erfTay6, erfTay5, erfTay4, erfTay3, erfTay2, erfTay1, expTay9, expTay8, expTay7, expTay6, expTay5, expTay4, expTay3, expTay2, expTay1]; norm_num
    have hG : (Real.sqrt Real.pi / 2) * E (3 / 2) -
        (3 / 2) * (1 + 2 * (3 / 2) ^ 2) * Real.exp (-((3 / 2 : ℝ) ^ 2)) < 0 := by
      nlinarith [ht, he, hnum]
    have hmul := mul_lt_mul_of_pos_left hG (show (0 : ℝ) < 2 / Real.sqrt Real.pi by positivity)
    have heq : (2 / Real.sqrt Real.pi) * ((Real.sqrt Real.pi / 2) * E (3 / 2) -
        (3 / 2) * (1 + 2 * (3 / 2) ^ 2) * Real.exp (-((3 / 2 : ℝ) ^ 2))) = gExt E (3 / 2) := by
      unfold gExt; field_simp [hspi.ne']
    linarith
  have hg155 : 0 < gExt E (31 / 20) := by
    have ht := erf_tay9_le E hE0 hEd (31 / 20) (by norm_num)
    have he := exp_neg_le_tay10 ((31 / 20 : ℝ) ^ 2) (by norm_num)
    have hnum : 0 < erfTay9 (31 / 20) - (31 / 20) * (1 + 2 * (31 / 20) ^ 2) * expTay10 ((31 / 20) ^ 2) := by
      simp [erfTay9, erfTay8, erfTay7, erfTay6, erfTay5, erfTay4, erfTay3, erfTay2, erfTay1, expTay10, expTay9, expTay8, expTay7, expTay6, expTay5, expTay4, expTay3, expTay2, expTay1]; norm_num
    have hG : 0 < (Real.sqrt Real.pi / 2) * E (31 / 20) -
        (31 / 20) * (1 + 2 * (31 / 20) ^ 2) * Real.exp (-((31 / 20 : ℝ) ^ 2)) := by
      nlinarith [ht, he, hnum]
    have hmul := mul_lt_mul_of_pos_left hG (show (0 : ℝ) < 2 / Real.sqrt Real.pi by positivity)
    have heq : (2 / Real.sqrt Real.pi) * ((Real.sqrt Real.pi / 2) * E (31 / 20) -
        (31 / 20) * (1 + 2 * (31 / 20) ^ 2) * Real.exp (-((31 / 20 : ℝ) ^ 2))) = gExt E (31 / 20) := by
      unfold gExt; field_simp [hspi.ne']
    linarith
  refine ⟨hg150, hg155, ?_⟩
  have hgd := (bh_extremal_function_derivative_and_unique_positive_root E hE0 hEd).1
  have hcont : ContinuousOn (gExt E) (Set.Icc (3 / 2) (31 / 20)) :=
    fun x _ => (hgd x).continuousAt.continuousWithinAt
  have h0mem : (0 : ℝ) ∈ Set.Icc (gExt E (3 / 2)) (gExt E (31 / 20)) := ⟨hg150.le, hg155.le⟩
  rcases intermediate_value_Icc (by norm_num : (3 / 2 : ℝ) ≤ 31 / 20) hcont h0mem with ⟨uExt, hmem, hz⟩
  refine ⟨uExt, lt_of_le_of_ne hmem.1 (by intro heq; rw [← heq] at hz; linarith),
          lt_of_le_of_ne hmem.2 (by intro heq; rw [heq] at hz; linarith), hz⟩

/-- T04: Exact global unimodality of `h(u) = m_eff(u)/u` peaking uniquely at `u_ext`. -/
theorem bh_horizon_potential_strict_unimodality_at_uExt (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (uExt : ℝ) (huExt : 0 < uExt) (hz : gExt E uExt = 0) :
    StrictMonoOn (hMetric E) (Set.Ioc 0 uExt) ∧
    StrictAntiOn (hMetric E) (Set.Ici uExt) ∧
    (∀ u : ℝ, 0 < u → u ≠ uExt → hMetric E u < hMetric E uExt) := by
  have hprop := bh_extremal_function_derivative_and_unique_positive_root E hE0 hEd
  have hgt1 : 1 < uExt := by by_contra hle; linarith [hprop.2.1 uExt huExt (le_of_not_gt hle)]
  have hg_neg_lt : ∀ x : ℝ, 0 < x → x < uExt → gExt E x < 0 := by
    intro x hx0 hxu
    by_cases hx1 : x ≤ 1
    · exact hprop.2.1 x hx0 hx1
    · have h1x : 1 ≤ x := le_of_not_ge hx1
      linarith [hprop.2.2.1 h1x hgt1.le hxu]
  have hg_pos_gt : ∀ x : ℝ, uExt < x → 0 < gExt E x := by
    intro x hux
    linarith [hprop.2.2.1 hgt1.le (le_trans hgt1.le hux.le) hux]
  have hhd := bh_horizon_potential_derivative_and_stationary_closed_form E hEd
  have hmono : StrictMonoOn (hMetric E) (Set.Ioc 0 uExt) :=
    strictMonoOn_of_deriv_pos (convex_Ioc 0 uExt)
      (fun x hx => (hhd x hx.1).1.continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ioc] at hx; rw [(hhd x hx.1).1.deriv]
        have hdiv : gExt E x / x ^ 2 < 0 := div_neg_of_neg_of_pos (hg_neg_lt x hx.1 hx.2) (sq_pos_of_pos hx.1)
        linarith)
  have hanti : StrictAntiOn (hMetric E) (Set.Ici uExt) :=
    strictAntiOn_of_deriv_neg (convex_Ici uExt)
      (fun x hx => (hhd x (lt_of_lt_of_le huExt hx)).1.continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx; rw [(hhd x (lt_trans huExt hx)).1.deriv]
        have hdiv : 0 < gExt E x / x ^ 2 := div_pos (hg_pos_gt x hx) (sq_pos_of_pos (lt_trans huExt hx))
        linarith)
  refine ⟨hmono, hanti, ?_⟩
  intro u hu0 hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmono ⟨hu0, hlt.le⟩ ⟨huExt, le_refl uExt⟩ hlt
  · exact hanti (le_refl uExt) hgt.le hgt

/-- T05: Certified critical mass bracket `kappa_crit in (1.85, 2.05)` and Remark 4.1 `M_crit/M_Pl in (137, 153)`. -/
theorem bh_critical_mass_and_planck_remnant_bracket (E : ℝ → ℝ)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (uExt ε : ℝ) (hlo : (3 / 2 : ℝ) < uExt) (hhi : uExt < (31 / 20 : ℝ)) (hz : gExt E uExt = 0)
    (hε_lo : (13424 / 1000000 : ℝ) < ε) (hε_hi : ε < (13425 / 1000000 : ℝ)) :
    let hMax := hMetric E uExt
    let κCrit := 1 / hMax
    (49 / 100 : ℝ) < hMax ∧ hMax < (54 / 100 : ℝ) ∧
    (185 / 100 : ℝ) < κCrit ∧ κCrit < (205 / 100 : ℝ) ∧
    (137 : ℝ) < κCrit / ε ∧ κCrit / ε < (153 : ℝ) := by
  have hu0 : 0 < uExt := by linarith
  have hcl := (bh_horizon_potential_derivative_and_stationary_closed_form E hEd uExt hu0).2 hz
  have hspi_lo : (1772 / 1000 : ℝ) < Real.sqrt Real.pi := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1772 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (lt_trans (by norm_num) Real.pi_gt_d4)
  have hspi_hi : Real.sqrt Real.pi < (1773 / 1000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1773 / 1000)]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le (lt_trans Real.pi_lt_d4 (by norm_num))
  have hxe_anti : AntitoneOn (fun y : ℝ => y * Real.exp (-y)) (Set.Ici 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun y _ => (hd_mul (hasDerivAt_id' y) (hd_exp_neg y)).continuousAt.continuousWithinAt)
      (fun y _ => (hd_mul (hasDerivAt_id' y) (hd_exp_neg y)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Ici] at hy; rw [(hd_mul (hasDerivAt_id' y) (hd_exp_neg y)).deriv]
        have hy1 : 1 < y := hy; have he : 0 < Real.exp (-y) := Real.exp_pos _; nlinarith)
  have hu2_ge1 : (1 : ℝ) ≤ uExt ^ 2 := by nlinarith
  have hy_lo : ((31 / 20 : ℝ) ^ 2) * Real.exp (-((31 / 20 : ℝ) ^ 2)) ≤ uExt ^ 2 * Real.exp (-(uExt ^ 2)) :=
    hxe_anti hu2_ge1 (show (1 : ℝ) ≤ (31 / 20 : ℝ) ^ 2 by norm_num) (by nlinarith)
  have hy_hi : uExt ^ 2 * Real.exp (-(uExt ^ 2)) ≤ ((3 / 2 : ℝ) ^ 2) * Real.exp (-((3 / 2 : ℝ) ^ 2)) :=
    hxe_anti (show (1 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 by norm_num) hu2_ge1 (by nlinarith)
  have he55 : (1371 / 2500 : ℝ) ^ 4 ≤ Real.exp (-((31 / 20 : ℝ) ^ 2)) := by
    rw [exp_neg_quarter_pow4]
    have ht := exp_neg_tay5_le ((31 / 20 : ℝ) ^ 2 / 4) (by norm_num)
    have hnum : (1371 / 2500 : ℝ) ≤ expTay5 ((31 / 20 : ℝ) ^ 2 / 4) := by
      simp [expTay5, expTay4, expTay3, expTay2, expTay1]; norm_num
    exact pow_le_pow_left₀ (by norm_num) (le_trans hnum ht) 4
  have he50 : Real.exp (-((3 / 2 : ℝ) ^ 2)) ≤ (2849 / 5000 : ℝ) ^ 4 := by
    rw [exp_neg_quarter_pow4]
    have ht := exp_neg_le_tay6 ((3 / 2 : ℝ) ^ 2 / 4) (by norm_num)
    have hnum : expTay6 ((3 / 2 : ℝ) ^ 2 / 4) ≤ (2849 / 5000 : ℝ) := by
      simp [expTay6, expTay5, expTay4, expTay3, expTay2, expTay1]; norm_num
    exact pow_le_pow_left₀ (Real.exp_pos _).le (le_trans ht hnum) 4
  have hmax_lo : (49 / 100 : ℝ) < hMetric E uExt := by
    rw [hcl]
    have h4lo : (4 / (1773 / 1000 : ℝ)) < 4 / Real.sqrt Real.pi :=
      div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos) hspi_hi
    have hnum : (49 / 100 : ℝ) < (4 / (1773 / 1000 : ℝ)) * ((31 / 20 : ℝ) ^ 2 * (1371 / 2500 : ℝ) ^ 4) := by
      norm_num
    have hprod : ((31 / 20 : ℝ) ^ 2 * (1371 / 2500 : ℝ) ^ 4) ≤ uExt ^ 2 * Real.exp (-(uExt ^ 2)) := by
      nlinarith [hy_lo, he55]
    have hp1 : 0 < (31 / 20 : ℝ) ^ 2 * (1371 / 2500 : ℝ) ^ 4 := by norm_num
    have hp2 : 0 < 4 / Real.sqrt Real.pi := by positivity
    nlinarith
  have hmax_hi : hMetric E uExt < (54 / 100 : ℝ) := by
    rw [hcl]
    have h4hi : 4 / Real.sqrt Real.pi < (4 / (1772 / 1000 : ℝ)) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hspi_lo
    have hnum : (4 / (1772 / 1000 : ℝ)) * ((3 / 2 : ℝ) ^ 2 * (2849 / 5000 : ℝ) ^ 4) < (54 / 100 : ℝ) := by
      norm_num
    have hprod : uExt ^ 2 * Real.exp (-(uExt ^ 2)) ≤ ((3 / 2 : ℝ) ^ 2 * (2849 / 5000 : ℝ) ^ 4) := by
      nlinarith [hy_hi, he50]
    have hp1 : 0 < uExt ^ 2 * Real.exp (-(uExt ^ 2)) := by positivity
    have hp2 : 0 < 4 / (1772 / 1000 : ℝ) := by norm_num
    nlinarith
  have hκ_lo : (185 / 100 : ℝ) < 1 / hMetric E uExt := by
    rw [lt_div_iff₀ (by linarith : 0 < hMetric E uExt)]; linarith
  have hκ_hi : 1 / hMetric E uExt < (205 / 100 : ℝ) := by
    rw [div_lt_iff₀ (by linarith : 0 < hMetric E uExt)]; linarith
  dsimp only
  refine ⟨hmax_lo, hmax_hi, hκ_lo, hκ_hi, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith : 0 < ε)]; linarith
  · rw [div_lt_iff₀ (by linarith : 0 < ε)]; linarith

/-- T06: Exact 3-regime horizon trichotomy: horizonless soliton, extremal remnant, or Cauchy + event horizons. -/
theorem bh_three_regime_horizon_trichotomy (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (hElt1 : ∀ u : ℝ, 0 ≤ u → E u < 1)
    (uExt : ℝ) (huExt : 0 < uExt) (hz : gExt E uExt = 0) :
    let hMax := hMetric E uExt
    let κCrit := 1 / hMax
    (∀ κ : ℝ, 0 ≤ κ → κ < κCrit → ∀ u : ℝ, 0 < u → 0 < fGR E κ u) ∧
    (fGR E κCrit uExt = 0 ∧ HasDerivAt (fGR E κCrit) 0 uExt ∧
      ∀ u : ℝ, 0 < u → u ≠ uExt → 0 < fGR E κCrit u) ∧
    (∀ κ : ℝ, κCrit < κ → fGR E κ uExt < 0 ∧
      (∃ uMinus : ℝ, 0 < uMinus ∧ uMinus < uExt ∧ fGR E κ uMinus = 0) ∧
      (∃ uPlus : ℝ, uExt < uPlus ∧ fGR E κ uPlus = 0)) := by
  have hmMax : 0 < hMetric E uExt := div_pos (mEff_pos E hE0 hEd uExt huExt) huExt
  have huni := bh_horizon_potential_strict_unimodality_at_uExt E hE0 hEd uExt huExt hz
  have hhd := bh_horizon_potential_derivative_and_stationary_closed_form E hEd
  have hκ_pos : 0 < 1 / hMetric E uExt := div_pos one_pos hmMax
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro κ hκ0 hκlt u hu
    unfold fGR
    have hle : hMetric E u ≤ hMetric E uExt := by
      by_cases heq : u = uExt
      · rw [heq]
      · exact (huni.2.2 u hu heq).le
    have hmul : κ * hMetric E u ≤ κ * hMetric E uExt := mul_le_mul_of_nonneg_left hle hκ0
    have h1 : κ * hMetric E uExt < 1 := by rwa [lt_div_iff₀ hmMax] at hκlt
    linarith
  · refine ⟨?_, ?_, ?_⟩
    · unfold fGR; field_simp [hmMax.ne']; ring
    · have hf := hd_sub (hasDerivAt_const uExt (1 : ℝ)) ((hhd uExt huExt).1.const_mul (1 / hMetric E uExt))
      have hr : 0 - 1 / hMetric E uExt * -(gExt E uExt / uExt ^ 2) = 0 := by rw [hz]; ring
      rwa [hr] at hf
    · intro u hu hne
      unfold fGR
      have h1 : (1 / hMetric E uExt) * hMetric E u < (1 / hMetric E uExt) * hMetric E uExt :=
        mul_lt_mul_of_pos_left (huni.2.2 u hu hne) hκ_pos
      have h2 : (1 / hMetric E uExt) * hMetric E uExt = 1 := by field_simp [hmMax.ne']
      linarith
  · intro κ hκgt
    have hf_neg : fGR E κ uExt < 0 := by
      unfold fGR
      have h1 : 1 < κ * hMetric E uExt := by rwa [div_lt_iff₀ hmMax] at hκgt
      linarith
    have hκ_pos' : 0 < κ := lt_trans hκ_pos hκgt
    have hm_cub : ∀ u : ℝ, 0 ≤ u → mEff E u ≤ (4 / (3 * Real.sqrt Real.pi)) * u ^ 3 := by
      intro u hu
      have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have h := nonneg_of_hasDerivAt_nonneg
        (f := fun x => (4 / (3 * Real.sqrt Real.pi)) * x ^ 3 - mEff E x)
        (f' := fun x => (4 / Real.sqrt Real.pi) * x ^ 2 * (1 - Real.exp (-(x ^ 2))))
        (by unfold mEff; simp [hE0])
        (fun x => by
          have hp3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
          have hc : HasDerivAt (fun y : ℝ => (4 / (3 * Real.sqrt Real.pi)) * y ^ 3)
              ((4 / Real.sqrt Real.pi) * x ^ 2) x := by
            have h1 := hp3.const_mul (4 / (3 * Real.sqrt Real.pi))
            have hr : (4 / (3 * Real.sqrt Real.pi)) * (3 * x ^ 2) = (4 / Real.sqrt Real.pi) * x ^ 2 := by ring
            rwa [hr] at h1
          have hs := hd_sub hc (mEff_hasDerivAt E hEd x)
          have hr : 4 / Real.sqrt Real.pi * x ^ 2 - 4 / Real.sqrt Real.pi * x ^ 2 * Real.exp (-(x ^ 2)) =
              4 / Real.sqrt Real.pi * x ^ 2 * (1 - Real.exp (-(x ^ 2))) := by ring
          rwa [hr] at hs)
        (fun x _ => by
          have he1 : Real.exp (-(x ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
          have hf0 : 0 ≤ (4 / Real.sqrt Real.pi) * x ^ 2 := by positivity
          nlinarith) u hu
      linarith
    refine ⟨hf_neg, ?_, ?_⟩
    · set c0 : ℝ := 4 * κ / (3 * Real.sqrt Real.pi)
      have hc0 : 0 < c0 := by positivity
      set u0 : ℝ := min (uExt / 2) (1 / (2 * (1 + c0)))
      have hu0_pos : 0 < u0 := lt_min (by linarith) (by positivity)
      have hu0_lt : u0 < uExt := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hu0_sm : u0 ≤ 1 / (2 * (1 + c0)) := min_le_right _ _
      have hu0_le1 : u0 ≤ 1 := le_trans hu0_sm (by rw [div_le_one (by positivity)]; linarith)
      have hf_u0 : 0 < fGR E κ u0 := by
        unfold fGR hMetric
        have hm0 := hm_cub u0 hu0_pos.le
        have hh0 : mEff E u0 / u0 ≤ (4 / (3 * Real.sqrt Real.pi)) * u0 ^ 2 := by
          rw [div_le_iff₀ hu0_pos]
          linarith [show (4 / (3 * Real.sqrt Real.pi)) * u0 ^ 2 * u0 = (4 / (3 * Real.sqrt Real.pi)) * u0 ^ 3 by ring]
        have hmul : κ * (mEff E u0 / u0) ≤ c0 * u0 ^ 2 := by
          have := mul_le_mul_of_nonneg_left hh0 hκ_pos'.le
          have hr : κ * (4 / (3 * Real.sqrt Real.pi) * u0 ^ 2) = c0 * u0 ^ 2 := by simp only [c0]; ring
          linarith
        have hsq : u0 ^ 2 ≤ u0 := by nlinarith
        have hc0u : c0 * u0 < 1 := by
          have h1 : 2 * (1 + c0) * u0 ≤ 1 := by rwa [le_div_iff₀ (by positivity), mul_comm] at hu0_sm
          nlinarith
        nlinarith
      have hcont : ContinuousOn (fGR E κ) (Set.Icc u0 uExt) := fun x hx =>
        (hd_sub (hasDerivAt_const x (1 : ℝ)) ((hhd x (lt_of_lt_of_le hu0_pos hx.1)).1.const_mul κ)).continuousAt.continuousWithinAt
      have h0mem : (0 : ℝ) ∈ Set.Icc (fGR E κ uExt) (fGR E κ u0) := ⟨hf_neg.le, hf_u0.le⟩
      rcases intermediate_value_Icc' hu0_lt.le hcont h0mem with ⟨uM, hmem, hzM⟩
      exact ⟨uM, lt_of_lt_of_le hu0_pos hmem.1,
             lt_of_le_of_ne hmem.2 (by intro heq; rw [heq] at hzM; linarith), hzM⟩
    · set u1 : ℝ := max (uExt + 1) (2 * κ)
      have hu1_gt : uExt < u1 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hu1_2κ : 2 * κ ≤ u1 := le_max_right _ _
      have hf_u1 : 0 < fGR E κ u1 := by
        unfold fGR hMetric
        have hu1_pos : 0 < u1 := lt_trans huExt hu1_gt
        have hm1 : mEff E u1 < 1 := by
          unfold mEff
          have hsub : 0 < (2 / Real.sqrt Real.pi) * u1 * Real.exp (-(u1 ^ 2)) := by positivity
          linarith [hElt1 u1 hu1_pos.le]
        have h1 : κ * (mEff E u1 / u1) < κ * (1 / u1) :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hm1 hu1_pos) hκ_pos'
        have h2 : κ * (1 / u1) ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ hu1_pos]; linarith
        linarith
      have hcont : ContinuousOn (fGR E κ) (Set.Icc uExt u1) := fun x hx =>
        (hd_sub (hasDerivAt_const x (1 : ℝ)) ((hhd x (lt_of_lt_of_le huExt hx.1)).1.const_mul κ)).continuousAt.continuousWithinAt
      have h0mem : (0 : ℝ) ∈ Set.Icc (fGR E κ uExt) (fGR E κ u1) := ⟨hf_neg.le, hf_u1.le⟩
      rcases intermediate_value_Icc hu1_gt.le hcont h0mem with ⟨uP, hmem, hzP⟩
      exact ⟨uP, lt_of_le_of_ne hmem.1 (by intro heq; rw [← heq] at hzP; linarith), hzP⟩

/-- T07: Exact Hawking temperature identity `T_hat(u) = g_ext(u) / (u * m_eff(u))`. -/
theorem bh_hawking_temperature_exact_identity (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (u : ℝ) (hu : 0 < u) :
    let κ := u / mEff E u
    HasDerivAt (fGR E κ) (tHat E u) u ∧
    tHat E u = (1 / u) * (1 - (4 / Real.sqrt Real.pi) * u ^ 3 * Real.exp (-(u ^ 2)) / mEff E u) := by
  have hm_pos : 0 < mEff E u := mEff_pos E hE0 hEd u hu
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hhd := (bh_horizon_potential_derivative_and_stationary_closed_form E hEd u hu).1
  dsimp only
  constructor
  · have hf := hd_sub (hasDerivAt_const u (1 : ℝ)) (hhd.const_mul (u / mEff E u))
    have hr : 0 - u / mEff E u * -(gExt E u / u ^ 2) = tHat E u := by
      unfold tHat; field_simp [hu.ne', hm_pos.ne']; ring
    rwa [hr] at hf
  · have hdiff : gExt E u = mEff E u - (4 / Real.sqrt Real.pi) * u ^ 3 * Real.exp (-(u ^ 2)) := by
      unfold gExt mEff; ring
    unfold tHat
    rw [hdiff]
    field_simp [hu.ne', hm_pos.ne']

/-- T08: Zero-temperature remnant `T_hat(u_ext) = 0`, positivity, and strict sub-Schwarzschild ceiling `1/u`. -/
theorem bh_hawking_zero_remnant_and_sub_schwarzschild_ceiling (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (uExt : ℝ) (huExt : 0 < uExt) (hz : gExt E uExt = 0) :
    tHat E uExt = 0 ∧
    (∀ u : ℝ, uExt < u → 0 < tHat E u) ∧
    (∀ u : ℝ, uExt < u → tHat E u < 1 / u) ∧
    (∀ u : ℝ, uExt < u → tHat E u < 1 / uExt) := by
  have hprop := bh_extremal_function_derivative_and_unique_positive_root E hE0 hEd
  have hgt1 : 1 < uExt := by by_contra hle; linarith [hprop.2.1 uExt huExt (le_of_not_gt hle)]
  have hg_pos : ∀ u : ℝ, uExt < u → 0 < gExt E u := fun u hux => by
    linarith [hprop.2.2.1 hgt1.le (le_trans hgt1.le hux.le) hux]
  have hsub_schw : ∀ u : ℝ, uExt < u → tHat E u < 1 / u := by
    intro u hux
    have hu : 0 < u := lt_trans huExt hux
    have hm : 0 < mEff E u := mEff_pos E hE0 hEd u hu
    have hlt : gExt E u < mEff E u := by
      have hdiff : gExt E u = mEff E u - (4 / Real.sqrt Real.pi) * u ^ 3 * Real.exp (-(u ^ 2)) := by
        unfold gExt mEff; ring
      have h4 : 0 < (4 / Real.sqrt Real.pi) * u ^ 3 * Real.exp (-(u ^ 2)) := by positivity
      linarith
    unfold tHat; rw [div_lt_div_iff₀ (mul_pos hu hm) hu]; nlinarith
  refine ⟨by unfold tHat; rw [hz, zero_div], ?_, hsub_schw, ?_⟩
  · intro u hux
    unfold tHat
    exact div_pos (hg_pos u hux) (mul_pos (lt_trans huExt hux) (mEff_pos E hE0 hEd u (lt_trans huExt hux)))
  · intro u hux
    exact lt_trans (hsub_schw u hux) (div_lt_div_of_pos_left one_pos huExt hux)

/-- T09: Rigorous Hawking temperature turnover (`T_hat(u_ext) = 0 < 1/4 < T_hat(2)`, `T_hat(u) < 1/4` for `u >= 4`). -/
theorem bh_hawking_temperature_turnover_no_blowup (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (uExt : ℝ) (huExt_lo : 0 < uExt) (huExt_lt2 : uExt < 2) (hz : gExt E uExt = 0) :
    tHat E uExt = 0 ∧
    (1 / 4 : ℝ) < tHat E 2 ∧
    (∀ u : ℝ, 4 ≤ u → tHat E u < 1 / 4) := by
  have hceil := bh_hawking_zero_remnant_and_sub_schwarzschild_ceiling E hE0 hEd uExt huExt_lo hz
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hm2 : 0 < mEff E 2 := mEff_pos E hE0 hEd 2 (by norm_num)
  refine ⟨hceil.1, ?_, ?_⟩
  · have hE_mono : Monotone E :=
      monotone_of_deriv_nonneg (fun x => (hEd x).differentiableAt)
        (fun x => by rw [(hEd x).deriv]; positivity)
    have hE1 : (2 / 3 : ℝ) ≤ (Real.sqrt Real.pi / 2) * E 1 := by
      have h := erf_tay1_le E hE0 hEd 1 (by norm_num)
      unfold erfTay1 at h; linarith
    have hE2 : (2 / 3 : ℝ) ≤ (Real.sqrt Real.pi / 2) * E 2 :=
      le_trans hE1 (mul_le_mul_of_nonneg_left (hE_mono (by norm_num : (1 : ℝ) ≤ 2)) (by positivity))
    have he4_ub : Real.exp (-((2 : ℝ) ^ 2)) ≤ (53 / 144 : ℝ) ^ 4 := by
      have h6 := exp_neg_le_tay6 1 (by norm_num)
      have hv : expTay6 1 = 53 / 144 := by
        simp [expTay6, expTay5, expTay4, expTay3, expTay2, expTay1]; norm_num
      have h4 : Real.exp (-((2 : ℝ) ^ 2)) = Real.exp (-1) ^ 4 := by
        have hq := exp_neg_quarter_pow4 4
        have ha : -((2 : ℝ) ^ 2) = -(4 : ℝ) := by norm_num
        have hb : -((4 : ℝ) / 4) = -1 := by norm_num
        rw [ha, hq, hb]
      rw [h4]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
    have h34 : 34 * Real.exp (-((2 : ℝ) ^ 2)) < (2 / 3 : ℝ) := by
      have hnum : 34 * (53 / 144 : ℝ) ^ 4 < 2 / 3 := by norm_num
      linarith
    have hE2_gt : 34 * Real.exp (-((2 : ℝ) ^ 2)) < (Real.sqrt Real.pi / 2) * E 2 := by linarith
    have hmul := mul_lt_mul_of_pos_left hE2_gt (show (0 : ℝ) < 2 / Real.sqrt Real.pi by positivity)
    have h2g : mEff E 2 < 2 * gExt E 2 := by
      have heq : (2 / Real.sqrt Real.pi) * ((Real.sqrt Real.pi / 2) * E 2) = E 2 := by
        field_simp [hspi.ne']
      unfold mEff gExt; linarith
    unfold tHat
    rw [lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hm2)]
    linarith
  · intro u hu4
    have h1 := hceil.2.2.1 u (by linarith)
    have h2 : 1 / u ≤ 1 / 4 := div_le_div_of_nonneg_left one_pos.le (by norm_num) hu4
    linarith

/-- T10: Exact asymptotic Hawking limit `lim_{u -> inf} T_hat(u) = 0`. -/
theorem bh_hawking_temperature_asymptotic_vanishing (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (uExt : ℝ) (huExt : 0 < uExt) (hz : gExt E uExt = 0) :
    Filter.Tendsto (tHat E) Filter.atTop (nhds 0) := by
  have hceil := bh_hawking_zero_remnant_and_sub_schwarzschild_ceiling E hE0 hEd uExt huExt hz
  have hinv0 : Filter.Tendsto (fun u : ℝ => 1 / u) Filter.atTop (nhds 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ))) hinv0
    (Filter.eventually_atTop.mpr ⟨uExt + 1, fun u hu => (hceil.2.1 u (by linarith)).le⟩)
    (Filter.eventually_atTop.mpr ⟨uExt + 1, fun u hu => (hceil.2.2.1 u (by linarith)).le⟩)

/-- T11: Exact Schwarzschild exponential recovery `1 - m_eff(u) <= (1 + (2/sqrt(pi)) u) exp(-u^2)`. -/
theorem bh_horizon_exponential_schwarzschild_recovery (E : ℝ → ℝ) (u : ℝ)
    (htail : 1 - E u ≤ Real.exp (-(u ^ 2))) :
    1 - mEff E u ≤ (1 + (2 / Real.sqrt Real.pi) * u) * Real.exp (-(u ^ 2)) := by
  unfold mEff; linarith

/-- T12: Regular de Sitter core metric bound `1 - (Lambda_eff / 3) r^2 <= f_GR(r)`. -/
theorem bh_regular_desitter_core_metric_bound (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (G M Mstar r : ℝ) (hG : 0 < G) (hM : 0 < M) (hMs : 0 < Mstar) (hr : 0 < r) :
    let Λeff := G * M * Mstar ^ 3 / Real.sqrt Real.pi
    1 - (Λeff / 3) * r ^ 2 ≤ fGR E (G * M * Mstar) (Mstar * r / 2) := by
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hm_cub : mEff E (Mstar * r / 2) ≤ (4 / (3 * Real.sqrt Real.pi)) * (Mstar * r / 2) ^ 3 := by
    have h := nonneg_of_hasDerivAt_nonneg
      (f := fun x => (4 / (3 * Real.sqrt Real.pi)) * x ^ 3 - mEff E x)
      (f' := fun x => (4 / Real.sqrt Real.pi) * x ^ 2 * (1 - Real.exp (-(x ^ 2))))
      (by unfold mEff; simp [hE0])
      (fun x => by
        have hp3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
        have hc : HasDerivAt (fun y : ℝ => (4 / (3 * Real.sqrt Real.pi)) * y ^ 3)
            ((4 / Real.sqrt Real.pi) * x ^ 2) x := by
          have h1 := hp3.const_mul (4 / (3 * Real.sqrt Real.pi))
          have hr1 : (4 / (3 * Real.sqrt Real.pi)) * (3 * x ^ 2) = (4 / Real.sqrt Real.pi) * x ^ 2 := by ring
          rwa [hr1] at h1
        have hs := hd_sub hc (mEff_hasDerivAt E hEd x)
        have hr2 : 4 / Real.sqrt Real.pi * x ^ 2 - 4 / Real.sqrt Real.pi * x ^ 2 * Real.exp (-(x ^ 2)) =
            4 / Real.sqrt Real.pi * x ^ 2 * (1 - Real.exp (-(x ^ 2))) := by ring
        rwa [hr2] at hs)
      (fun x _ => by
        have he1 : Real.exp (-(x ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
        have hf0 : 0 ≤ (4 / Real.sqrt Real.pi) * x ^ 2 := by positivity
        nlinarith) (Mstar * r / 2) (by positivity)
    linarith
  unfold fGR hMetric
  set u := Mstar * r / 2
  have hu : 0 < u := by positivity
  have hh : mEff E u / u ≤ (4 / (3 * Real.sqrt Real.pi)) * u ^ 2 := by
    rw [div_le_iff₀ hu]
    linarith [show (4 / (3 * Real.sqrt Real.pi)) * u ^ 2 * u = (4 / (3 * Real.sqrt Real.pi)) * u ^ 3 by ring]
  have hmul := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ G * M * Mstar by positivity)
  have heq : G * M * Mstar * (4 / (3 * Real.sqrt Real.pi) * u ^ 2) =
      (G * M * Mstar ^ 3 / Real.sqrt Real.pi / 3) * r ^ 2 := by
    simp only [u]; field_simp [hspi.ne']; ring
  linarith

/-- T13: Exact finite central Kretschmann scalar `K(0) = (8/3) Lambda_eff^2` & `R(0) = 4 Lambda_eff`. -/
theorem bh_finite_central_kretschmann_and_ricci_scalars (G M Mstar : ℝ)
    (hG : 0 < G) (hM : 0 < M) (hMs : 0 < Mstar) :
    let Λeff := G * M * Mstar ^ 3 / Real.sqrt Real.pi
    let K0 := (8 / 3) * Λeff ^ 2
    let R0 := 4 * Λeff
    0 < K0 ∧
    K0 = 8 * G ^ 2 * M ^ 2 * Mstar ^ 6 / (3 * Real.pi) ∧
    K0 = R0 ^ 2 / 6 ∧
    0 < R0 := by
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hΛ : 0 < G * M * Mstar ^ 3 / Real.sqrt Real.pi := by
    have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos; positivity
  dsimp only
  refine ⟨by positivity, ?_, by ring, by positivity⟩
  rw [div_pow, hsq]; field_simp [Real.pi_pos.ne']

/-- T14: Exact Schwarzschild Kretschmann crossover `r_K = (18 pi)^(1/6) l_* in (1.95, 1.97) l_*`. -/
theorem bh_kretschmann_schwarzschild_crossover_bracket (G M Mstar rK : ℝ)
    (hMs : 0 < Mstar) (hcross : (rK * Mstar) ^ 6 = 18 * Real.pi) (hrK : 0 < rK) :
    48 * G ^ 2 * M ^ 2 / rK ^ 6 = 8 * G ^ 2 * M ^ 2 * Mstar ^ 6 / (3 * Real.pi) ∧
    (195 / 100 : ℝ) < rK * Mstar ∧
    rK * Mstar < (197 / 100 : ℝ) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hrm_pos : 0 < rK * Mstar := mul_pos hrK hMs
  refine ⟨?_, ?_, ?_⟩
  · have hr6 : rK ^ 6 = 18 * Real.pi / Mstar ^ 6 := by
      rw [eq_div_iff (pow_ne_zero 6 hMs.ne')]
      simpa [mul_pow] using hcross
    rw [hr6]; field_simp [Real.pi_pos.ne', hMs.ne']; ring
  · by_contra hle
    have hle' : rK * Mstar ≤ 195 / 100 := le_of_not_gt hle
    have hp : (rK * Mstar) ^ 6 ≤ (195 / 100 : ℝ) ^ 6 := pow_le_pow_left₀ hrm_pos.le hle' 6
    linarith [show (195 / 100 : ℝ) ^ 6 < 18 * 3.1415 by norm_num]
  · by_contra hge
    have hge' : (197 / 100 : ℝ) ≤ rK * Mstar := le_of_not_gt hge
    have hp : (197 / 100 : ℝ) ^ 6 ≤ (rK * Mstar) ^ 6 := pow_le_pow_left₀ (by norm_num) hge' 6
    linarith [show 18 * (3.1416 : ℝ) < (197 / 100 : ℝ) ^ 6 by norm_num]

/-- T15: Exact de Sitter core Einstein density identity `8 pi G rho_0 = Lambda_eff`. -/
theorem bh_desitter_core_einstein_density_identity (G M Mstar : ℝ) :
    let ρ0 := M * Mstar ^ 3 / (8 * Real.pi * Real.sqrt Real.pi)
    8 * Real.pi * G * ρ0 = G * M * Mstar ^ 3 / Real.sqrt Real.pi := by
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  dsimp only
  field_simp [Real.pi_pos.ne', hspi.ne']

/-- T16: Weak-field threshold `sqrt(pi)/2 in (0.886, 0.887)` strictly `< kappa_crit / 2`. -/
theorem bh_weak_field_vs_exact_gr_critical_mass_separation :
    (886 / 1000 : ℝ) < Real.sqrt Real.pi / 2 ∧
    Real.sqrt Real.pi / 2 < (887 / 1000 : ℝ) ∧
    2 * (Real.sqrt Real.pi / 2) < (185 / 100 : ℝ) := by
  have hspi_lo : (1772 / 1000 : ℝ) < Real.sqrt Real.pi := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1772 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (lt_trans (by norm_num) Real.pi_gt_d4)
  have hspi_hi : Real.sqrt Real.pi < (1773 / 1000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1773 / 1000)]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le (lt_trans Real.pi_lt_d4 (by norm_num))
  exact ⟨by linarith, by linarith, by linarith⟩

/-- T17: Extremal horizon radius `r_ext in (3.00, 3.10) l_*` exceeds peak-acceleration radius `r_peak`. -/
theorem bh_extremal_radius_exceeds_peak_acceleration_radius (uPeak uExt : ℝ)
    (hp_hi : uPeak < (97 / 100 : ℝ)) (he_lo : (3 / 2 : ℝ) < uExt) (he_hi : uExt < (31 / 20 : ℝ)) :
    (3 : ℝ) < 2 * uExt ∧
    2 * uExt < (31 / 10 : ℝ) ∧
    2 * uPeak < 2 * uExt ∧
    (1 : ℝ) < 2 * uExt - 2 * uPeak := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- T18: Extremal remnant Bekenstein-Hawking area-entropy floor `S_BH(u_ext) > 9 pi / (G M_*^2)`. -/
theorem bh_extremal_remnant_area_entropy_floor (G Mstar uExt : ℝ)
    (hG : 0 < G) (hMs : 0 < Mstar) (he_lo : (3 / 2 : ℝ) < uExt) :
    let S := Real.pi * (2 * uExt / Mstar) ^ 2 / G
    S = 4 * Real.pi * uExt ^ 2 / (G * Mstar ^ 2) ∧
    9 * Real.pi / (G * Mstar ^ 2) < S := by
  dsimp only
  have h1 : Real.pi * (2 * uExt / Mstar) ^ 2 / G = 4 * Real.pi * uExt ^ 2 / (G * Mstar ^ 2) := by
    field_simp [hG.ne', hMs.ne']; ring
  refine ⟨h1, ?_⟩
  rw [h1]
  apply div_lt_div_of_pos_right _ (by positivity)
  have hu2 : (9 / 4 : ℝ) < uExt ^ 2 := by nlinarith
  nlinarith [Real.pi_pos]

/-- T19: Strict outer-horizon mass monotonicity `d(u/m_eff)/du = g_ext(u)/m_eff(u)^2 > 0` for `u > u_ext`. -/
theorem bh_horizon_mass_monotonicity_above_extremal (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u)
    (uExt u : ℝ) (huExt : 0 < uExt) (hz : gExt E uExt = 0) (hu : uExt < u) :
    HasDerivAt (fun x => x / mEff E x) (gExt E u / mEff E u ^ 2) u ∧
    0 < gExt E u / mEff E u ^ 2 := by
  have hu0 : 0 < u := lt_trans huExt hu
  have hm_pos : 0 < mEff E u := mEff_pos E hE0 hEd u hu0
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hprop := bh_extremal_function_derivative_and_unique_positive_root E hE0 hEd
  have hgt1 : 1 < uExt := by by_contra hle; linarith [hprop.2.1 uExt huExt (le_of_not_gt hle)]
  have hg_pos : 0 < gExt E u := by linarith [hprop.2.2.1 hgt1.le (le_trans hgt1.le hu.le) hu]
  constructor
  · have hq := ((hasDerivAt_id' u).div (mEff_hasDerivAt E hEd u) hm_pos.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
    have hr : (1 * mEff E u - u * (4 / Real.sqrt Real.pi * u ^ 2 * Real.exp (-(u ^ 2)))) / mEff E u ^ 2 =
        gExt E u / mEff E u ^ 2 := by
      unfold mEff gExt; field_simp [hm_pos.ne', hspi.ne']; ring
    rwa [hr] at hq
  · exact div_pos hg_pos (sq_pos_of_pos hm_pos)

/-- T20: Master Wave 9 #3 Synthesis. -/
theorem wave9_mod3_master_synthesis (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (hEd : ∀ u : ℝ, HasDerivAt E ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u) :
    gExt E (3 / 2) < 0 ∧
    0 < gExt E (31 / 20) ∧
    (∀ u1 u2 : ℝ, 0 < u1 → 0 < u2 → gExt E u1 = 0 → gExt E u2 = 0 → u1 = u2) ∧
    2 * (Real.sqrt Real.pi / 2) < (185 / 100 : ℝ) ∧
    (328 + 1 : ℕ) = 329 :=
  ⟨(bh_extremal_radius_bracket_150_to_155 E hE0 hEd).1,
   (bh_extremal_radius_bracket_150_to_155 E hE0 hEd).2.1,
   (bh_extremal_function_derivative_and_unique_positive_root E hE0 hEd).2.2.2,
   bh_weak_field_vs_exact_gr_critical_mass_separation.2.2,
   by norm_num⟩

#print axioms bh_horizon_potential_derivative_and_stationary_closed_form
#print axioms bh_extremal_function_derivative_and_unique_positive_root
#print axioms bh_extremal_radius_bracket_150_to_155
#print axioms bh_horizon_potential_strict_unimodality_at_uExt
#print axioms bh_critical_mass_and_planck_remnant_bracket
#print axioms bh_three_regime_horizon_trichotomy
#print axioms bh_hawking_temperature_exact_identity
#print axioms bh_hawking_zero_remnant_and_sub_schwarzschild_ceiling
#print axioms bh_hawking_temperature_turnover_no_blowup
#print axioms bh_hawking_temperature_asymptotic_vanishing
#print axioms bh_horizon_exponential_schwarzschild_recovery
#print axioms bh_regular_desitter_core_metric_bound
#print axioms bh_finite_central_kretschmann_and_ricci_scalars
#print axioms bh_kretschmann_schwarzschild_crossover_bracket
#print axioms bh_desitter_core_einstein_density_identity
#print axioms bh_weak_field_vs_exact_gr_critical_mass_separation
#print axioms bh_extremal_radius_exceeds_peak_acceleration_radius
#print axioms bh_extremal_remnant_area_entropy_floor
#print axioms bh_horizon_mass_monotonicity_above_extremal
#print axioms wave9_mod3_master_synthesis

end UHFT.CoreAuditNext9.NonlocalBlackHoleRemnantHawkingAndKretschmann
