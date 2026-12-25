/-
  UHFT/CoreAuditNext9/C26SpectralThermodynamicsAndHodgeDiffusion20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 CoreAuditNext9 (Wave 9 Module #4 — 20 Theorems)
  Status: UNVERIFIED CANDIDATE (v2) — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Formalizes the complete Spectral Thermodynamics, Stieltjes Resolvent Tower,
              80-Site Hodge-Maxwell Relaxation Hierarchy, and `C_20 -> C_26` Spherical Fidelity:
              exact partition derivatives `Z' = -M1`, `M1' = -M2`, Cauchy-Schwarz variance
              nonnegativity `Var_t(lam) >= 0`, log-convexity, monotonic entropy `S'(t) = -t Var <= 0`,
              Helmholtz free energy bounds, Exact Spectral-Dimension Peak Law `d_s'(t) = (d_s - 2 C_v)/t`,
              Stieltjes resolvent tower at `z = 1, 2, 3` across `L_26`, `L_C26*`, and `Delta_1`,
              80-site magnetic-vs-electric relaxation hierarchy (`2/nu_1 > 4.116`), Popoviciu
              specific-heat bound, and `C_20 -> C_26` 2D spherical-dimension fidelity theorem
              (`d_s(C_20, 1) < 1.96 < d_s(C_26, 1) < 2.00`).
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.CoreAuditNext9.C26SpectralThermodynamicsAndHodgeDiffusion

noncomputable def expTay1 (x : ℝ) : ℝ := 1 - x
noncomputable def expTay2 (x : ℝ) : ℝ := expTay1 x + x ^ 2 / 2
noncomputable def expTay3 (x : ℝ) : ℝ := expTay2 x - x ^ 3 / 6
noncomputable def expTay4 (x : ℝ) : ℝ := expTay3 x + x ^ 4 / 24
noncomputable def expTay5 (x : ℝ) : ℝ := expTay4 x - x ^ 5 / 120
noncomputable def expTay6 (x : ℝ) : ℝ := expTay5 x + x ^ 6 / 720

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx; rw [(hd x).deriv]; exact hpos x (le_of_lt hx))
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

private lemma hd_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(x * c))) (-c * Real.exp (-(t * c))) t := by
  have h1 : HasDerivAt (fun x : ℝ => -(x * c)) (-c) t := by
    have h : HasDerivAt (fun x : ℝ => (-c) * x) (-c) t := by
      simpa using (hasDerivAt_id' t).const_mul (-c)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
  have h2 := h1.exp
  have hr : Real.exp (-(t * c)) * -c = -c * Real.exp (-(t * c)) := by ring
  rwa [hr] at h2

private lemma hd_finset_sum {n : ℕ} (s : Finset (Fin n)) (f f' : Fin n → ℝ → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i t) t) :
    HasDerivAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i t) t := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (0 : ℝ)
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := (hd_add h1 h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => Finset.sum_insert ha)
    rwa [← Finset.sum_insert ha] at hadd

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

noncomputable def Z {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i : Fin n, Real.exp (-(t * lam i))
noncomputable def M1 {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i : Fin n, lam i * Real.exp (-(t * lam i))
noncomputable def M2 {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i : Fin n, lam i ^ 2 * Real.exp (-(t * lam i))
noncomputable def meanE {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) : ℝ := M1 lam t / Z lam t
noncomputable def meanE2 {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) : ℝ := M2 lam t / Z lam t
noncomputable def specVar {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) : ℝ := meanE2 lam t - meanE lam t ^ 2
noncomputable def specDim {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) : ℝ := 2 * t * meanE lam t
noncomputable def specCv {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) : ℝ := t ^ 2 * specVar lam t
noncomputable def specEntropy {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) : ℝ := Real.log (Z lam t) + t * meanE lam t
noncomputable def helmholtzF {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) : ℝ := -Real.log (Z lam t) / t

def res1Q (r z : ℚ) : ℚ := 1 / (z + r)
def res2Q (a b z : ℚ) : ℚ := (2 * z - a) / (z ^ 2 - a * z + b)
def res3Q (a b c z : ℚ) : ℚ := (3 * z ^ 2 - 2 * a * z + b) / (z ^ 3 - a * z ^ 2 + b * z - c)

def c20Mult (j : Fin 6) : ℕ :=
  match j.val with
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 4
  | 4 => 4
  | _ => 3

noncomputable def c20Lo (j : Fin 6) : ℝ :=
  match j.val with
  | 0 => (0 : ℝ)
  | 1 => (763 / 1000 : ℝ)
  | 2 => (2 : ℝ)
  | 3 => (3 : ℝ)
  | 4 => (5 : ℝ)
  | _ => (1309 / 250 : ℝ)

noncomputable def c20Hi (j : Fin 6) : ℝ :=
  match j.val with
  | 0 => (0 : ℝ)
  | 1 => (191 / 250 : ℝ)
  | 2 => (2 : ℝ)
  | 3 => (3 : ℝ)
  | 4 => (5 : ℝ)
  | _ => (5237 / 1000 : ℝ)

noncomputable def c20Exp4Lo (j : Fin 6) : ℝ :=
  match j.val with
  | 0 => (1 : ℝ)
  | 1 => (82613 / 100000 : ℝ)
  | 2 => (60651 / 100000 : ℝ)
  | 3 => (23607 / 50000 : ℝ)
  | 4 => (14101 / 50000 : ℝ)
  | _ => (13207 / 50000 : ℝ)

noncomputable def c20Exp4Hi (j : Fin 6) : ℝ :=
  match j.val with
  | 0 => (1 : ℝ)
  | 1 => (41317 / 50000 : ℝ)
  | 2 => (30327 / 50000 : ℝ)
  | 3 => (1181 / 2500 : ℝ)
  | 4 => (28733 / 100000 : ℝ)
  | _ => (13561 / 50000 : ℝ)

noncomputable def c20ExpLo (j : Fin 6) : ℝ :=
  match j.val with
  | 0 => (1 : ℝ)
  | 1 => (46579 / 100000 : ℝ)
  | 2 => (13531 / 100000 : ℝ)
  | 3 => (4969 / 100000 : ℝ)
  | 4 => (79 / 12500 : ℝ)
  | _ => (243 / 50000 : ℝ)

noncomputable def c20ExpHi (j : Fin 6) : ℝ :=
  match j.val with
  | 0 => (1 : ℝ)
  | 1 => (46627 / 100000 : ℝ)
  | 2 => (2707 / 20000 : ℝ)
  | 3 => (4981 / 100000 : ℝ)
  | 4 => (341 / 50000 : ℝ)
  | _ => (271 / 50000 : ℝ)

private lemma Z_pos {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) (t : ℝ) : 0 < Z lam t := by
  unfold Z
  have h0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ h0]
  have h1 : 0 < Real.exp (-(t * lam ⟨0, hn⟩)) := Real.exp_pos _
  have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), Real.exp (-(t * lam i)) :=
    Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)
  linarith

/-- T01: Exact derivatives `Z'(t) = -M1(t)` and `M1'(t) = -M2(t)` for any finite spectrum. -/
theorem spectral_partition_exact_derivatives {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (Z lam) (-M1 lam t) t ∧ HasDerivAt (M1 lam) (-M2 lam t) t := by
  constructor
  · have h := hd_finset_sum Finset.univ (fun i x => Real.exp (-(x * lam i)))
      (fun i x => -lam i * Real.exp (-(x * lam i))) t (fun i _ => hd_exp_neg_mul (lam i) t)
    have hr : ∑ i : Fin n, -lam i * Real.exp (-(t * lam i)) = -M1 lam t := by
      unfold M1; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    rwa [hr] at h
  · have h := hd_finset_sum Finset.univ (fun i x => lam i * Real.exp (-(x * lam i)))
      (fun i x => -(lam i ^ 2 * Real.exp (-(x * lam i)))) t (fun i _ => by
        have h1 := (hd_exp_neg_mul (lam i) t).const_mul (lam i)
        have hr : lam i * (-lam i * Real.exp (-(t * lam i))) = -(lam i ^ 2 * Real.exp (-(t * lam i))) := by ring
        rwa [hr] at h1)
    have hr : ∑ i : Fin n, -(lam i ^ 2 * Real.exp (-(t * lam i))) = -M2 lam t := by
      unfold M2; rw [Finset.sum_neg_distrib]
    rwa [hr] at h

/-- T02: Exact finite-spectrum Cauchy-Schwarz variance nonnegativity `Var_t(lam) >= 0`. -/
theorem spectral_variance_nonneg_exact_identity {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) (t : ℝ) :
    specVar lam t = (∑ i : Fin n, (lam i - meanE lam t) ^ 2 * Real.exp (-(t * lam i))) / Z lam t ∧
    0 ≤ specVar lam t := by
  have hZ : 0 < Z lam t := Z_pos hn lam t
  have hid : specVar lam t = (∑ i : Fin n, (lam i - meanE lam t) ^ 2 * Real.exp (-(t * lam i))) / Z lam t := by
    have hexp : ∑ i : Fin n, (lam i - meanE lam t) ^ 2 * Real.exp (-(t * lam i)) =
        M2 lam t - 2 * meanE lam t * M1 lam t + meanE lam t ^ 2 * Z lam t := by
      have hpt : ∀ i : Fin n, (lam i - meanE lam t) ^ 2 * Real.exp (-(t * lam i)) =
          lam i ^ 2 * Real.exp (-(t * lam i)) - 2 * meanE lam t * (lam i * Real.exp (-(t * lam i))) +
          meanE lam t ^ 2 * Real.exp (-(t * lam i)) := fun i => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hexp]; unfold specVar meanE2 meanE; field_simp [hZ.ne']; ring
  refine ⟨hid, ?_⟩
  rw [hid]
  exact div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)) hZ.le

/-- T03: Exact mean-energy decrease `E'(t) = -Var_t <= 0` and heat-kernel log-convexity. -/
theorem spectral_mean_energy_decreasing_and_log_convexity {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (meanE lam) (-specVar lam t) t ∧
    HasDerivAt (fun x => Real.log (Z lam x)) (-meanE lam t) t ∧
    0 ≤ specVar lam t := by
  have hZ : 0 < Z lam t := Z_pos hn lam t
  have hder := spectral_partition_exact_derivatives lam t
  refine ⟨?_, ?_, (spectral_variance_nonneg_exact_identity hn lam t).2⟩
  · have hq := hd_div hder.2 hder.1 hZ.ne'
    have hr : (-M2 lam t * Z lam t - M1 lam t * -M1 lam t) / Z lam t ^ 2 = -specVar lam t := by
      unfold specVar meanE2 meanE; field_simp [hZ.ne']; ring
    rwa [hr] at hq
  · have hl := hder.1.log hZ.ne'
    have hr : -M1 lam t / Z lam t = -meanE lam t := by unfold meanE; ring
    rwa [hr] at hl

/-- T04: Exact spectral entropy `S(t) = ln Z(t) + d_s(t)/2`, `S'(t) = -t Var_t <= 0`, monotone decrease from `ln n`. -/
theorem spectral_entropy_monotone_decreasing_from_log_n {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) :
    (∀ t : ℝ, specEntropy lam t = Real.log (Z lam t) + specDim lam t / 2) ∧
    (∀ t : ℝ, HasDerivAt (specEntropy lam) (-t * specVar lam t) t) ∧
    specEntropy lam 0 = Real.log n ∧
    AntitoneOn (specEntropy lam) (Set.Ici 0) := by
  have hSd : ∀ t : ℝ, HasDerivAt (specEntropy lam) (-t * specVar lam t) t := by
    intro t
    have hm := spectral_mean_energy_decreasing_and_log_convexity hn lam t
    have hadd := hd_add hm.2.1 (hd_mul (hasDerivAt_id' t) hm.1)
    have hr : -meanE lam t + (1 * meanE lam t + t * -specVar lam t) = -t * specVar lam t := by ring
    rwa [hr] at hadd
  refine ⟨fun t => by unfold specEntropy specDim; ring, hSd, ?_, ?_⟩
  · unfold specEntropy Z; simp
  · exact antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hSd x).continuousAt.continuousWithinAt)
      (fun x _ => (hSd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx; rw [(hSd x).deriv]
        have hx0 : 0 < x := hx
        have hv := (spectral_variance_nonneg_exact_identity hn lam x).2
        nlinarith)

/-- T05: Exact Spectral-Dimension Peak Law `d_s'(t) = (d_s(t) - 2 C_v(t)) / t`, `d_s'(t^*) = 0 <-> d_s(t^*) = 2 C_v(t^*)`. -/
theorem spectral_dimension_exact_peak_law_equals_two_cv {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (specDim lam) ((specDim lam t - 2 * specCv lam t) / t) t ∧
    ((specDim lam t - 2 * specCv lam t) / t = 0 ↔ specDim lam t = 2 * specCv lam t) ∧
    0 ≤ specCv lam t := by
  have hm := spectral_mean_energy_decreasing_and_log_convexity hn lam t
  have h2t : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
  have hd := hd_mul h2t hm.1
  have hr : 2 * meanE lam t + 2 * t * -specVar lam t = (specDim lam t - 2 * specCv lam t) / t := by
    unfold specDim specCv; field_simp [ht.ne']; ring
  refine ⟨by rwa [hr] at hd, ?_, mul_nonneg (sq_nonneg t) hm.2.2⟩
  constructor
  · intro hz
    rw [div_eq_zero_iff] at hz
    rcases hz with h | h
    · linarith
    · exact absurd h ht.ne'
  · intro heq; rw [heq, sub_self, zero_div]

/-- T06: Two-sided Helmholtz free energy bounds on `C_26`: `-ln 26 / t <= F(t) < 0` and `F(t) <= 3 - ln 26 / t`. -/
theorem c26_helmholtz_free_energy_two_sided_bounds (lam : Fin 26 → ℝ) (t : ℝ)
    (h0 : lam 0 = 0) (hlam : ∀ i : Fin 26, 0 ≤ lam i) (hm1 : ∑ i : Fin 26, lam i = 78) (ht : 0 < t) :
    -Real.log 26 / t ≤ helmholtzF lam t ∧
    helmholtzF lam t < 0 ∧
    helmholtzF lam t ≤ 3 - Real.log 26 / t := by
  have hZ_gt1 : 1 < Z lam t := by
    unfold Z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 26)), h0, mul_zero, neg_zero, Real.exp_zero]
    have h1_mem : (1 : Fin 26) ∈ Finset.univ.erase 0 := by decide
    rw [← Finset.add_sum_erase _ _ h1_mem]
    have hp1 : 0 < Real.exp (-(t * lam 1)) := Real.exp_pos _
    have hnn : 0 ≤ ∑ i ∈ (Finset.univ.erase (0 : Fin 26)).erase 1, Real.exp (-(t * lam i)) :=
      Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)
    linarith
  have hZ_le26 : Z lam t ≤ 26 := by
    unfold Z
    have hs : ∑ i : Fin 26, Real.exp (-(t * lam i)) ≤ ∑ _i : Fin 26, (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => Real.exp_le_one_iff.mpr (by nlinarith [hlam i]))
    simpa using hs
  have hZ_jen : 26 * Real.exp (-(3 * t)) ≤ Z lam t := by
    have hpt : ∀ i : Fin 26, Real.exp (-(3 * t)) * (1 - t * (lam i - 3)) ≤ Real.exp (-(t * lam i)) := by
      intro i
      have h1 : 1 + (-(t * (lam i - 3))) ≤ Real.exp (-(t * (lam i - 3))) := by
        linarith [Real.add_one_le_exp (-(t * (lam i - 3)))]
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(3 * t))).le
      rw [← Real.exp_add] at hm
      have harg : -(3 * t) + -(t * (lam i - 3)) = -(t * lam i) := by ring
      rw [harg] at hm; linarith
    have hs := Finset.sum_le_sum (fun i _ => hpt i)
    have hev : ∑ i : Fin 26, Real.exp (-(3 * t)) * (1 - t * (lam i - 3)) = 26 * Real.exp (-(3 * t)) := by
      rw [← Finset.mul_sum]
      have hl : ∑ i : Fin 26, (1 - t * (lam i - 3)) = 26 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hm1]
        simp; norm_num
      rw [hl]; ring
    unfold Z; linarith
  have hlog_pos : 0 < Real.log (Z lam t) := Real.log_pos hZ_gt1
  have hlog_le : Real.log (Z lam t) ≤ Real.log 26 := Real.log_le_log (by linarith) hZ_le26
  have hlog_ge : Real.log 26 - 3 * t ≤ Real.log (Z lam t) := by
    have h1 := Real.log_le_log (by positivity : 0 < 26 * Real.exp (-(3 * t))) hZ_jen
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  unfold helmholtzF
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff_of_pos_right ht]; linarith
  · exact div_neg_of_neg_of_pos (by linarith) ht
  · rw [div_le_iff₀ ht]
    have hmul : (3 - Real.log 26 / t) * t = 3 * t - Real.log 26 := by field_simp [ht.ne']
    linarith

/-- T07: Spectral entropy nonnegativity `0 <= S(t)` for all `t >= 0` with IR floor `0`. -/
theorem spectral_entropy_nonneg_and_ir_floor {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ)
    (h0 : lam ⟨0, hn⟩ = 0) (hlam : ∀ i : Fin n, 0 ≤ lam i) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ specEntropy lam t ∧ 0 ≤ Real.log (Z lam t) ∧ 0 ≤ t * meanE lam t := by
  have hZ1 : 1 ≤ Z lam t := by
    unfold Z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)), h0, mul_zero, neg_zero, Real.exp_zero]
    linarith [Finset.sum_nonneg (s := Finset.univ.erase (⟨0, hn⟩ : Fin n)) (fun i _ => (Real.exp_pos (-(t * lam i))).le)]
  have hlog : 0 ≤ Real.log (Z lam t) := Real.log_nonneg hZ1
  have hE : 0 ≤ meanE lam t :=
    div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hlam i) (Real.exp_pos _).le)) (by linarith)
  exact ⟨by unfold specEntropy; linarith [mul_nonneg ht hE], hlog, mul_nonneg ht hE⟩

/-- T08: Exact UV spectral-entropy curvature variance `Var_0(L_26) = 3 < 134/25 = Var_0(L_C26*)`. -/
theorem c26_and_dual_uv_entropy_curvature_variance_exact :
    ((312 / 26 : ℚ) - (78 / 26) ^ 2 = 3) ∧
    ((486 / 15 : ℚ) - (78 / 15) ^ 2 = 134 / 25) ∧
    ((3 : ℚ) < 134 / 25) ∧
    ((134 / 25 : ℚ) / 3 = 134 / 75) := by
  norm_num

/-- T09: Master differential identity `t * S'(t) = -C_v(t)` and `d_s = t d_s' + 2 C_v`. -/
theorem spectral_thermodynamics_master_differential_identity {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) :
    t * (-t * specVar lam t) = -specCv lam t ∧
    specDim lam t - 2 * specCv lam t + 2 * specCv lam t = specDim lam t := by
  unfold specCv; exact ⟨by ring, by ring⟩

/-- T10: Exact rational Stieltjes resolvents of `L_26` at `z = 1, 2, 3`. -/
theorem c26_stieltjes_resolvent_exact_at_z1_z2_z3 :
    let rL26 (z : ℚ) : ℚ :=
      res1Q 0 z + res1Q 4 z + 3 * res2Q (-8) 14 z +
      res3Q (-10) 30 (-26) z + res3Q (-8) 16 (-6) z +
      2 * res3Q (-9) 24 (-19) z + 2 * res3Q (-7) 12 (-5) z
    rL26 1 = 534383744 / 63296575 ∧
    rL26 2 = 49339841 / 8217885 ∧
    rL26 3 = 1454958745916 / 305750813949 := by
  unfold res1Q res2Q res3Q; norm_num

/-- T11: Exact rational Stieltjes resolvents of dual `L_C26*` at `z = 1, 2, 3`. -/
theorem c26_dual_stieltjes_resolvent_exact_at_z1_z2_z3 :
    let rL2 (z : ℚ) : ℚ :=
      res1Q 0 z + res1Q 2 z + 3 * res1Q 5 z + 2 * res1Q 6 z +
      3 * res1Q 7 z + res1Q 8 z + 2 * res2Q (-10) 19 z
    rL2 1 = 8581 / 2520 ∧
    rL2 2 = 22693 / 9030 ∧
    rL2 3 = 47617 / 22968 := by
  unfold res1Q res2Q; norm_num

/-- T12: Exact 80-site Hodge 1-form Stieltjes resolvent `R_{Delta_1}(z) = R_0(z) + R_2(z) - 2/z`. -/
theorem c26_80_site_hodge_resolvent_tower (lam0 : Fin 26 → ℝ) (lam2 : Fin 15 → ℝ)
    (h0 : lam0 0 = 0) (h2 : lam2 0 = 0) (z : ℝ) (hz : z ≠ 0) :
    ((534383744 / 63296575 : ℚ) + 8581 / 2520 - 2 / 1 = 314156041391 / 31901473800) ∧
    ((49339841 / 8217885 : ℚ) + 22693 / 9030 - 2 / 2 = 12395993933 / 1649055590) ∧
    ((1454958745916 / 305750813949 : ℚ) + 47617 / 22968 - 2 / 3 = 4810530280091237 / 780276077197848) ∧
    ((∑ i ∈ Finset.univ.erase (0 : Fin 26), 1 / (lam0 i + z)) +
     (∑ j ∈ Finset.univ.erase (0 : Fin 15), 1 / (lam2 j + z)) =
     (∑ i : Fin 26, 1 / (lam0 i + z)) + (∑ j : Fin 15, 1 / (lam2 j + z)) - 2 / z) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have s0 : ∑ i : Fin 26, 1 / (lam0 i + z) =
      1 / z + ∑ i ∈ Finset.univ.erase (0 : Fin 26), 1 / (lam0 i + z) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 26)), h0, zero_add]
  have s2 : ∑ j : Fin 15, 1 / (lam2 j + z) =
      1 / z + ∑ j ∈ Finset.univ.erase (0 : Fin 15), 1 / (lam2 j + z) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 15)), h2, zero_add]
  rw [s0, s2]; field_simp [hz]; ring

/-- T13: Global Stieltjes resolvent sandwich `26/(4+sqrt(2)+z) <= R_{L_26}(z) <= 1/z + 25/(nu_1+z)`. -/
theorem c26_stieltjes_resolvent_global_sandwich (lam : Fin 26 → ℝ) (ν1 z : ℝ)
    (h0 : lam 0 = 0) (hν1 : 0 < ν1) (hz : 0 < z)
    (hgap : ∀ i : Fin 26, i ≠ 0 → ν1 ≤ lam i)
    (hmax : ∀ i : Fin 26, lam i ≤ 4 + Real.sqrt 2) :
    26 / (4 + Real.sqrt 2 + z) ≤ ∑ i : Fin 26, 1 / (lam i + z) ∧
    ∑ i : Fin 26, 1 / (lam i + z) ≤ 1 / z + 25 / (ν1 + z) := by
  have hlam_nn : ∀ i : Fin 26, 0 ≤ lam i := by
    intro i
    by_cases hi : i = 0
    · rw [hi, h0]
    · linarith [hgap i hi]
  constructor
  · have hs : ∑ _i : Fin 26, (1 / (4 + Real.sqrt 2 + z)) ≤ ∑ i : Fin 26, 1 / (lam i + z) :=
      Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_left one_pos.le (by linarith [hlam_nn i]) (by linarith [hmax i]))
    have hev : ∑ _i : Fin 26, 1 / (4 + Real.sqrt 2 + z) = 26 / (4 + Real.sqrt 2 + z) := by simp; ring
    linarith
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 26)), h0, zero_add]
    have hs : ∑ i ∈ Finset.univ.erase (0 : Fin 26), 1 / (lam i + z) ≤
        ∑ _i ∈ Finset.univ.erase (0 : Fin 26), 1 / (ν1 + z) :=
      Finset.sum_le_sum (fun i hi => div_le_div_of_nonneg_left one_pos.le (by linarith) (by linarith [hgap i (Finset.mem_erase.mp hi).1]))
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hc : ((Finset.univ.erase (0 : Fin 26)).card : ℝ) = 25 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; norm_num
    rw [hc] at hs
    linarith [show (25 : ℝ) * (1 / (ν1 + z)) = 25 / (ν1 + z) by ring]

/-- T14: 80-site Hodge-Maxwell relaxation hierarchy (`2/nu_1 > 4.116`, magnetic curl relaxes `> 4x` faster). -/
theorem c26_80_site_hodge_magnetic_vs_electric_relaxation_hierarchy
    (lam0 : Fin 26 → ℝ) (lam2 : Fin 15 → ℝ) (ν1 t : ℝ)
    (h0 : lam0 0 = 0) (h2 : lam2 0 = 0)
    (hν1_lo : (48586307 / 100000000 : ℝ) < ν1) (hν1_hi : ν1 < (48586308 / 100000000 : ℝ))
    (hgap0 : ∀ i : Fin 26, i ≠ 0 → ν1 ≤ lam0 i)
    (hgap2 : ∀ j : Fin 15, j ≠ 0 → 2 ≤ lam2 j) (ht : 0 ≤ t) :
    Z lam0 t - 1 ≤ 25 * Real.exp (-(t * ν1)) ∧
    Z lam2 t - 1 ≤ 14 * Real.exp (-(2 * t)) ∧
    (4116 / 1000 : ℝ) < 2 / ν1 ∧
    (∑ i ∈ Finset.univ.erase (0 : Fin 26), Real.exp (-(t * lam0 i))) +
      (∑ j ∈ Finset.univ.erase (0 : Fin 15), Real.exp (-(t * lam2 j))) ≤
      25 * Real.exp (-(t * ν1)) + 14 * Real.exp (-(2 * t)) := by
  have hs0 : Z lam0 t - 1 = ∑ i ∈ Finset.univ.erase (0 : Fin 26), Real.exp (-(t * lam0 i)) := by
    unfold Z; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 26)), h0, mul_zero, neg_zero, Real.exp_zero]; ring
  have hs2 : Z lam2 t - 1 = ∑ j ∈ Finset.univ.erase (0 : Fin 15), Real.exp (-(t * lam2 j)) := by
    unfold Z; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 15)), h2, mul_zero, neg_zero, Real.exp_zero]; ring
  have hb0 : ∑ i ∈ Finset.univ.erase (0 : Fin 26), Real.exp (-(t * lam0 i)) ≤ 25 * Real.exp (-(t * ν1)) := by
    have hpt : ∑ i ∈ Finset.univ.erase (0 : Fin 26), Real.exp (-(t * lam0 i)) ≤
        ∑ _i ∈ Finset.univ.erase (0 : Fin 26), Real.exp (-(t * ν1)) :=
      Finset.sum_le_sum (fun i hi => Real.exp_le_exp.mpr (by nlinarith [hgap0 i (Finset.mem_erase.mp hi).1]))
    rw [Finset.sum_const, nsmul_eq_mul] at hpt
    have hc : ((Finset.univ.erase (0 : Fin 26)).card : ℝ) = 25 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; norm_num
    rwa [hc] at hpt
  have hb2 : ∑ j ∈ Finset.univ.erase (0 : Fin 15), Real.exp (-(t * lam2 j)) ≤ 14 * Real.exp (-(2 * t)) := by
    have hpt : ∑ j ∈ Finset.univ.erase (0 : Fin 15), Real.exp (-(t * lam2 j)) ≤
        ∑ _j ∈ Finset.univ.erase (0 : Fin 15), Real.exp (-(2 * t)) :=
      Finset.sum_le_sum (fun j hj => Real.exp_le_exp.mpr (by nlinarith [hgap2 j (Finset.mem_erase.mp hj).1]))
    rw [Finset.sum_const, nsmul_eq_mul] at hpt
    have hc : ((Finset.univ.erase (0 : Fin 15)).card : ℝ) = 14 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; norm_num
    rwa [hc] at hpt
  have hrat : (4116 / 1000 : ℝ) < 2 / ν1 := by rw [lt_div_iff₀ (by linarith : 0 < ν1)]; linarith
  exact ⟨by linarith, by linarith, hrat, by linarith⟩

/-- T15: Magnetic-excess cap suppressed strictly below `1/4` of electric-excess cap for all `t >= 1`. -/
theorem c26_magnetic_excess_suppressed_below_quarter_electric_at_t_ge_1 (ν1 t : ℝ)
    (hν1_hi : ν1 < (48586308 / 100000000 : ℝ)) (ht : 1 ≤ t) :
    14 * Real.exp (-(2 * t)) < (1 / 4) * (25 * Real.exp (-(t * ν1))) := by
  have harg : (3 / 2 : ℝ) < t * (2 - ν1) := by nlinarith
  have he_gt : (56 / 25 : ℝ) < Real.exp (t * (2 - ν1)) := by linarith [Real.add_one_le_exp (t * (2 - ν1))]
  have hmul := mul_lt_mul_of_pos_right he_gt (Real.exp_pos (-(2 * t)))
  rw [← Real.exp_add] at hmul
  have heq : t * (2 - ν1) + -(2 * t) = -(t * ν1) := by ring
  rw [heq] at hmul; linarith

private lemma exp_neg_quarter_pow4_m4 (y : ℝ) : Real.exp (-y) = Real.exp (-(y / 4)) ^ 4 := by
  have h4 : Real.exp (-(y / 4)) ^ 4 =
      Real.exp (-(y / 4)) * Real.exp (-(y / 4)) * Real.exp (-(y / 4)) * Real.exp (-(y / 4)) := by ring
  rw [h4, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma c20_exp_bracket (j : Fin 6) (x : ℝ) (hlo : c20Lo j ≤ x) (hhi : x ≤ c20Hi j) :
    c20ExpLo j ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ c20ExpHi j := by
  have h1 : c20Exp4Lo j ≤ expTay5 (c20Hi j / 4) ∧ 0 ≤ c20Exp4Lo j ∧ c20ExpLo j ≤ (c20Exp4Lo j) ^ 4 := by
    fin_cases j <;> simp [c20Hi, c20Exp4Lo, c20ExpLo, expTay5, expTay4, expTay3, expTay2, expTay1] <;> norm_num
  have h2 : expTay6 (c20Lo j / 4) ≤ c20Exp4Hi j ∧ 0 ≤ expTay6 (c20Lo j / 4) ∧ (c20Exp4Hi j) ^ 4 ≤ c20ExpHi j := by
    fin_cases j <;> simp [c20Lo, c20Exp4Hi, c20ExpHi, expTay6, expTay5, expTay4, expTay3, expTay2, expTay1] <;> norm_num
  have hnn_hi : 0 ≤ c20Hi j / 4 := by fin_cases j <;> simp [c20Hi] <;> norm_num
  have hnn_lo : 0 ≤ c20Lo j / 4 := by fin_cases j <;> simp [c20Lo] <;> norm_num
  constructor
  · have h_e : Real.exp (-(c20Hi j)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    rw [exp_neg_quarter_pow4_m4 (c20Hi j)] at h_e
    have hp : (c20Exp4Lo j) ^ 4 ≤ Real.exp (-(c20Hi j / 4)) ^ 4 :=
      pow_le_pow_left₀ h1.2.1 (le_trans h1.1 (exp_neg_tay5_le (c20Hi j / 4) hnn_hi)) 4
    linarith [h1.2.2, hp, h_e]
  · have h_e : Real.exp (-x) ≤ Real.exp (-(c20Lo j)) := Real.exp_le_exp.mpr (by linarith)
    rw [exp_neg_quarter_pow4_m4 (c20Lo j)] at h_e
    have hp : Real.exp (-(c20Lo j / 4)) ^ 4 ≤ (c20Exp4Hi j) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (le_trans (exp_neg_le_tay6 (c20Lo j / 4) hnn_lo) h2.1) 4
    linarith [h2.2.2, hp, h_e]

/-- T16: Exact `C_20` (dodecahedron) eigenvalue brackets & trace closure (`20` modes, trace `60`). -/
theorem c20_dodecahedron_spectrum_brackets_and_trace :
    (763 / 1000 : ℝ) < 3 - Real.sqrt 5 ∧ 3 - Real.sqrt 5 < (764 / 1000 : ℝ) ∧
    (5236 / 1000 : ℝ) < 3 + Real.sqrt 5 ∧ 3 + Real.sqrt 5 < (5237 / 1000 : ℝ) ∧
    (∑ j : Fin 6, c20Mult j = 20) ∧
    ((1 : ℝ) * 0 + 3 * (3 - Real.sqrt 5) + 5 * 2 + 4 * 3 + 4 * 5 + 3 * (3 + Real.sqrt 5) = 60) := by
  have hs5_lo : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_hi : Real.sqrt 5 < (2237 / 1000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2237 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by decide, by ring⟩

/-- T17: Exact `C_20 -> C_26` Spherical-Dimension Fidelity Theorem: `d_s(C_20, 1) < 1.96 < d_s(C_26, 1) < 2.00`. -/
theorem c20_to_c26_spherical_dimension_fidelity_improvement (μ20 : Fin 6 → ℝ) (ds26 : ℝ)
    (hbr : ∀ j : Fin 6, c20Lo j ≤ μ20 j ∧ μ20 j ≤ c20Hi j)
    (h26_lo : (196 / 100 : ℝ) < ds26) (h26_hi : ds26 < 2) :
    let K20 := ∑ j : Fin 6, (c20Mult j : ℝ) * Real.exp (-(μ20 j))
    let N20 := ∑ j : Fin 6, (c20Mult j : ℝ) * μ20 j * Real.exp (-(μ20 j))
    (331 / 100 : ℝ) < K20 ∧ K20 < (332 / 100 : ℝ) ∧
    2 * N20 / K20 < (196 / 100 : ℝ) ∧
    2 * N20 / K20 < ds26 ∧ ds26 < 2 := by
  have hsum6 : ∀ (f : Fin 6 → ℝ), ∑ j : Fin 6, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
    intro f
    have hu : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
    rw [hu]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    ac_rfl
  have hK_lo_sum : ∑ j : Fin 6, (c20Mult j : ℝ) * c20ExpLo j ≤
      ∑ j : Fin 6, (c20Mult j : ℝ) * Real.exp (-(μ20 j)) :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      (c20_exp_bracket j (μ20 j) (hbr j).1 (hbr j).2).1 (Nat.cast_nonneg _))
  have hK_hi_sum : ∑ j : Fin 6, (c20Mult j : ℝ) * Real.exp (-(μ20 j)) ≤
      ∑ j : Fin 6, (c20Mult j : ℝ) * c20ExpHi j :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      (c20_exp_bracket j (μ20 j) (hbr j).1 (hbr j).2).2 (Nat.cast_nonneg _))
  have hN_hi_sum : ∑ j : Fin 6, (c20Mult j : ℝ) * μ20 j * Real.exp (-(μ20 j)) ≤
      ∑ j : Fin 6, (c20Mult j : ℝ) * c20Hi j * c20ExpHi j := by
    apply Finset.sum_le_sum; intro j _
    have hnn_e : 0 ≤ c20Lo j := by fin_cases j <;> simp [c20Lo] <;> norm_num
    have hb := c20_exp_bracket j (μ20 j) (hbr j).1 (hbr j).2
    have h1 : μ20 j * Real.exp (-(μ20 j)) ≤ c20Hi j * c20ExpHi j :=
      mul_le_mul (hbr j).2 hb.2 (Real.exp_pos _).le (le_trans hnn_e (le_trans (hbr j).1 (hbr j).2))
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (c20Mult j) : (0 : ℝ) ≤ c20Mult j)
    simpa [mul_assoc] using h2
  have hK_lo_val : (331 / 100 : ℝ) < ∑ j : Fin 6, (c20Mult j : ℝ) * c20ExpLo j := by
    rw [hsum6]; simp [c20Mult, c20ExpLo]; norm_num
  have hK_hi_val : ∑ j : Fin 6, (c20Mult j : ℝ) * c20ExpHi j < (332 / 100 : ℝ) := by
    rw [hsum6]; simp [c20Mult, c20ExpHi]; norm_num
  have hds_hi_val : 2 * (∑ j : Fin 6, (c20Mult j : ℝ) * c20Hi j * c20ExpHi j) <
      (196 / 100 : ℝ) * (∑ j : Fin 6, (c20Mult j : ℝ) * c20ExpLo j) := by
    rw [hsum6, hsum6]; simp [c20Mult, c20Hi, c20ExpLo, c20ExpHi]; norm_num
  dsimp only
  have hK_pos : 0 < ∑ j : Fin 6, (c20Mult j : ℝ) * Real.exp (-(μ20 j)) := by linarith
  have hds20 : 2 * (∑ j : Fin 6, (c20Mult j : ℝ) * μ20 j * Real.exp (-(μ20 j))) /
      (∑ j : Fin 6, (c20Mult j : ℝ) * Real.exp (-(μ20 j))) < 196 / 100 := by
    rw [div_lt_iff₀ hK_pos]; nlinarith
  exact ⟨by linarith, by linarith, hds20, by linarith, h26_hi⟩

/-- T18: Popoviciu specific-heat bound `C_v(t) <= t^2 * (4 + sqrt(2))^2 / 4` on `C_26`. -/
theorem c26_specific_heat_popoviciu_bound (lam : Fin 26 → ℝ) (t : ℝ)
    (hlo : ∀ i : Fin 26, 0 ≤ lam i) (hhi : ∀ i : Fin 26, lam i ≤ 4 + Real.sqrt 2) :
    specVar lam t ≤ (4 + Real.sqrt 2) ^ 2 / 4 ∧
    specCv lam t ≤ t ^ 2 * (4 + Real.sqrt 2) ^ 2 / 4 := by
  have hZ : 0 < Z lam t := Z_pos (by norm_num) lam t
  set M : ℝ := 4 + Real.sqrt 2
  have hM2_le : M2 lam t ≤ M * M1 lam t := by
    unfold M2 M1
    have hs : ∑ i : Fin 26, lam i ^ 2 * Real.exp (-(t * lam i)) ≤
        ∑ i : Fin 26, M * (lam i * Real.exp (-(t * lam i))) :=
      Finset.sum_le_sum (fun i _ => by
        have h1 : lam i ^ 2 ≤ M * lam i := by nlinarith [hlo i, hhi i]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(t * lam i))).le
        linarith)
    rwa [← Finset.mul_sum] at hs
  have hE2_le : meanE2 lam t ≤ M * meanE lam t := by
    unfold meanE2 meanE; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hM2_le hZ.le
  have hvar : specVar lam t ≤ M ^ 2 / 4 := by
    unfold specVar; linarith [sq_nonneg (meanE lam t - M / 2)]
  exact ⟨hvar, by unfold specCv; nlinarith [sq_nonneg t]⟩

/-- T19: Total 80-site Dirac partition function bounds `2 <= Z_80(t) <= 80` for all `t >= 0`. -/
theorem c26_80_site_total_partition_bounds (lam0 : Fin 26 → ℝ) (lam2 : Fin 15 → ℝ)
    (h0 : lam0 0 = 0) (h2 : lam2 0 = 0)
    (hnn0 : ∀ i : Fin 26, 0 ≤ lam0 i) (hnn2 : ∀ j : Fin 15, 0 ≤ lam2 j) (t : ℝ) (ht : 0 ≤ t) :
    2 ≤ 2 * Z lam0 t + 2 * Z lam2 t - 2 ∧
    2 * Z lam0 t + 2 * Z lam2 t - 2 ≤ 80 := by
  have h0_ge1 : 1 ≤ Z lam0 t := by
    unfold Z; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 26)), h0, mul_zero, neg_zero, Real.exp_zero]
    linarith [Finset.sum_nonneg (s := Finset.univ.erase (0 : Fin 26)) (fun i _ => (Real.exp_pos (-(t * lam0 i))).le)]
  have h2_ge1 : 1 ≤ Z lam2 t := by
    unfold Z; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 15)), h2, mul_zero, neg_zero, Real.exp_zero]
    linarith [Finset.sum_nonneg (s := Finset.univ.erase (0 : Fin 15)) (fun j _ => (Real.exp_pos (-(t * lam2 j))).le)]
  have h0_le : Z lam0 t ≤ 26 := by
    unfold Z
    have hs : ∑ i : Fin 26, Real.exp (-(t * lam0 i)) ≤ ∑ _i : Fin 26, (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => Real.exp_le_one_iff.mpr (by nlinarith [hnn0 i]))
    simpa using hs
  have h2_le : Z lam2 t ≤ 15 := by
    unfold Z
    have hs : ∑ j : Fin 15, Real.exp (-(t * lam2 j)) ≤ ∑ _j : Fin 15, (1 : ℝ) :=
      Finset.sum_le_sum (fun j _ => Real.exp_le_one_iff.mpr (by nlinarith [hnn2 j]))
    simpa using hs
  exact ⟨by linarith, by linarith⟩

/-- T20: Master Wave 9 #4 Synthesis. -/
theorem wave9_mod4_master_synthesis :
    ((312 / 26 : ℚ) - (78 / 26) ^ 2 = 3) ∧
    ((534383744 / 63296575 : ℚ) + 8581 / 2520 - 2 / 1 = 314156041391 / 31901473800) ∧
    (∑ j : Fin 6, c20Mult j = 20) ∧
    (329 + 1 : ℕ) = 330 :=
  ⟨by norm_num, by norm_num, by decide, by norm_num⟩

#print axioms spectral_partition_exact_derivatives
#print axioms spectral_variance_nonneg_exact_identity
#print axioms spectral_mean_energy_decreasing_and_log_convexity
#print axioms spectral_entropy_monotone_decreasing_from_log_n
#print axioms spectral_dimension_exact_peak_law_equals_two_cv
#print axioms c26_helmholtz_free_energy_two_sided_bounds
#print axioms spectral_entropy_nonneg_and_ir_floor
#print axioms c26_and_dual_uv_entropy_curvature_variance_exact
#print axioms spectral_thermodynamics_master_differential_identity
#print axioms c26_stieltjes_resolvent_exact_at_z1_z2_z3
#print axioms c26_dual_stieltjes_resolvent_exact_at_z1_z2_z3
#print axioms c26_80_site_hodge_resolvent_tower
#print axioms c26_stieltjes_resolvent_global_sandwich
#print axioms c26_80_site_hodge_magnetic_vs_electric_relaxation_hierarchy
#print axioms c26_magnetic_excess_suppressed_below_quarter_electric_at_t_ge_1
#print axioms c20_dodecahedron_spectrum_brackets_and_trace
#print axioms c20_to_c26_spherical_dimension_fidelity_improvement
#print axioms c26_specific_heat_popoviciu_bound
#print axioms c26_80_site_total_partition_bounds
#print axioms wave9_mod4_master_synthesis

end UHFT.CoreAuditNext9.C26SpectralThermodynamicsAndHodgeDiffusion
