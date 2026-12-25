/-
  UHFT/TrackII/NonlocalHeatKernelGevrey20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 Track II.A (Barvinsky Heat-Kernel Bounds, Morisse Gevrey-Sobolev & KMR Curvature)
  Status: UNVERIFIED CANDIDATE — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Substantive proofs of Barvinsky-Vilkovisky (gr-qc/9404063) form-factor kernel
              positivity, symmetry, monotonicity, exact UV majorant B(xi) = (4/xi)*(1 - exp(-xi/4)) < 4/xi,
              and exact IR Taylor coefficients (1, -1/6, 1/60); Morisse (arXiv:1709.02591)
              Gevrey-Sobolev radius-shrinking contraction and Cauchy-Kowalevski derivative-loss
              bound k * exp(-delta * k) <= 1 / delta; and Koshelev-Melichev-Rachwal (arXiv:2512.18006)
              quadratic curvature positivity b_C * C^2 + b_R * R^2 >= 0.
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
  Epistemic Scope:
    Supportive Tier II.A analytic & finite-mode operator inequalities ONLY. Does NOT claim
    non-perturbative curved-space quantum gravity closure, does NOT derive Remark 4.1
    (M_* = 3.269e16 GeV), and does NOT modify Frozen Tier I (300 modules / 3,556 theorems).
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.TrackII.NonlocalHeatKernelGevrey

/-! ### 1. Barvinsky Form-Factor Kernel, Morisse Gevrey Radius & KMR Curvature Density -/

/-- Barvinsky–Vilkovisky heat-kernel integrand `K(alpha, xi) = exp(-alpha * (1 - alpha) * xi)`. -/
noncomputable def barvinskyKernel (α ξ : ℝ) : ℝ :=
  Real.exp (-(α * (1 - α) * ξ))

/-- Closed-form Barvinsky UV decay majorant `B(xi) = (4 / xi) * (1 - exp(-xi / 4))`. -/
noncomputable def barvinskyUvMajorant (ξ : ℝ) : ℝ :=
  (4 / ξ) * (1 - Real.exp (-(ξ / 4)))

/-- Exact primitive `F1(alpha) = alpha^2 / 2 - alpha^3 / 3` for `alpha * (1 - alpha)`. -/
noncomputable def barvinskyPrim1 (α : ℝ) : ℝ :=
  α ^ 2 / 2 - α ^ 3 / 3

/-- Exact primitive `F2(alpha) = (1/2) * (alpha^3 / 3 - alpha^4 / 2 + alpha^5 / 5)` for `(1/2) * (alpha * (1 - alpha))^2`. -/
noncomputable def barvinskyPrim2 (α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (α ^ 3 / 3 - α ^ 4 / 2 + α ^ 5 / 5)

/-- Second-order IR Taylor truncation `1 - xi / 6 + xi^2 / 60` of the Barvinsky form factor `f(xi)`. -/
noncomputable def barvinskyIrPoly (ξ : ℝ) : ℝ :=
  1 - ξ / 6 + ξ ^ 2 / 60

/-- Morisse Gevrey–Sobolev analyticity radius `tau(t) = tau0 - gamma * t`. -/
noncomputable def gevreyRadius (τ₀ γ t : ℝ) : ℝ :=
  τ₀ - γ * t

/-- Gevrey exponential frequency weight `exp(tau * k)`. -/
noncomputable def gevreyWeight (τ k : ℝ) : ℝ :=
  Real.exp (τ * k)

/-- Finite-mode Gevrey–Sobolev weighted energy `sum_i (1 + lam_i)^m * exp(2 * tau * mu_i) * u_i^2`. -/
noncomputable def gevreySobolevNormSq {N : ℕ} (m : ℕ) (τ : ℝ)
    (lam μ u : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (1 + lam i) ^ m * Real.exp (2 * τ * μ i) * (u i) ^ 2

/-- Koshelev–Melichev–Rachwal (arXiv:2512.18006) quadratic curvature density `b_C * C^2 + b_R * R^2`. -/
noncomputable def kmrCurvatureDensity (bC bR C R : ℝ) : ℝ :=
  bC * C ^ 2 + bR * R ^ 2


/-! ### 2. Sector A — Barvinsky–Vilkovisky Form-Factor Kernel Bounds (10 Theorems) -/

/-- T01: Nonnegativity of `alpha * (1 - alpha)` on `[0, 1]`. -/
theorem barvinsky_alpha_quad_nonneg (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    0 ≤ α * (1 - α) := by
  nlinarith

/-- T02: Sharp upper bound `alpha * (1 - alpha) <= 1 / 4` for all `alpha : ℝ` (attained at `alpha = 1 / 2`). -/
theorem barvinsky_alpha_quad_le_quarter (α : ℝ) :
    α * (1 - α) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (α - 1 / 2)]

/-- T03: Exact reflection symmetry `alpha * (1 - alpha) = (1 - alpha) * (1 - (1 - alpha))`. -/
theorem barvinsky_alpha_quad_symmetry (α : ℝ) :
    α * (1 - α) = (1 - α) * (1 - (1 - α)) := by
  ring

/-- T04: Left-half tent lower bound: for `0 <= alpha <= 1 / 2`, `alpha / 2 <= alpha * (1 - alpha)`. -/
theorem barvinsky_alpha_lower_half_left (α : ℝ) (h0 : 0 ≤ α) (hhalf : α ≤ 1 / 2) :
    α / 2 ≤ α * (1 - α) := by
  nlinarith

/-- T05: Right-half tent lower bound: for `1 / 2 <= alpha <= 1`, `(1 - alpha) / 2 <= alpha * (1 - alpha)`. -/
theorem barvinsky_alpha_lower_half_right (α : ℝ) (hhalf : 1 / 2 ≤ α) (h1 : α ≤ 1) :
    (1 - α) / 2 ≤ α * (1 - α) := by
  nlinarith

/-- T06: Positivity and unit upper bound `0 < barvinskyKernel alpha xi <= 1` for `alpha in [0, 1]` and `xi >= 0`. -/
theorem barvinsky_kernel_pos_and_le_one (α ξ : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (hξ : 0 ≤ ξ) :
    0 < barvinskyKernel α ξ ∧ barvinskyKernel α ξ ≤ 1 := by
  unfold barvinskyKernel
  refine ⟨Real.exp_pos _, ?_⟩
  have hprod : 0 ≤ α * (1 - α) * ξ := mul_nonneg (barvinsky_alpha_quad_nonneg α h0 h1) hξ
  calc Real.exp (-(α * (1 - α) * ξ)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

/-- T07: Antitonicity of the Barvinsky kernel in `xi`: `xi1 <= xi2 -> K(alpha, xi2) <= K(alpha, xi1)`. -/
theorem barvinsky_kernel_antitone_in_xi (α ξ₁ ξ₂ : ℝ)
    (h0 : 0 ≤ α) (h1 : α ≤ 1) (hξ : ξ₁ ≤ ξ₂) :
    barvinskyKernel α ξ₂ ≤ barvinskyKernel α ξ₁ := by
  unfold barvinskyKernel
  have ha : 0 ≤ α * (1 - α) := barvinsky_alpha_quad_nonneg α h0 h1
  apply Real.exp_le_exp.mpr
  nlinarith

/-- T08: Exponential tent domination on `[0, 1/2]`: `K(alpha, xi) <= exp(-alpha * xi / 2)` for `xi >= 0`. -/
theorem barvinsky_kernel_dominated_by_tent_left (α ξ : ℝ)
    (h0 : 0 ≤ α) (hhalf : α ≤ 1 / 2) (hξ : 0 ≤ ξ) :
    barvinskyKernel α ξ ≤ Real.exp (-(α * ξ / 2)) := by
  unfold barvinskyKernel
  have hlow : α / 2 ≤ α * (1 - α) := barvinsky_alpha_lower_half_left α h0 hhalf
  apply Real.exp_le_exp.mpr
  nlinarith

/-- T09: Strict UV decay majorant: for `xi > 0`, `0 < barvinskyUvMajorant xi < 4 / xi`. -/
theorem barvinsky_uv_majorant_strict_lt_four_over_xi (ξ : ℝ) (hξ : 0 < ξ) :
    0 < barvinskyUvMajorant ξ ∧ barvinskyUvMajorant ξ < 4 / ξ := by
  unfold barvinskyUvMajorant
  have hexp_pos : 0 < Real.exp (-(ξ / 4)) := Real.exp_pos _
  have hexp_lt : Real.exp (-(ξ / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfour : 0 < 4 / ξ := div_pos (by norm_num) hξ
  constructor
  · exact mul_pos hfour (by linarith)
  · nlinarith

/-- T10: Exact IR primitive evaluations (`1/6` and `1/60`) and global strict positivity of `1 - xi/6 + xi^2/60`. -/
theorem barvinsky_ir_taylor_coefficients_exact (ξ : ℝ) :
    barvinskyPrim1 1 - barvinskyPrim1 0 = 1 / 6 ∧
    barvinskyPrim2 1 - barvinskyPrim2 0 = 1 / 60 ∧
    0 < barvinskyIrPoly ξ := by
  unfold barvinskyPrim1 barvinskyPrim2 barvinskyIrPoly
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hsq : 1 - ξ / 6 + ξ ^ 2 / 60 = (ξ - 5) ^ 2 / 60 + 7 / 12 := by ring
  rw [hsq]
  nlinarith [sq_nonneg (ξ - 5)]


/-! ### 3. Sector B — Morisse Gevrey–Sobolev Radius Loss & KMR Curvature Positivity (10 Theorems) -/

/-- T11: Strict positivity of the Morisse Gevrey radius `tau(t) = tau0 - gamma * t > 0` before blowup horizon `tau0 / gamma`. -/
theorem gevrey_radius_pos_before_horizon (τ₀ γ t : ℝ)
    (hγ : 0 < γ) (ht : t < τ₀ / γ) :
    0 < gevreyRadius τ₀ γ t := by
  unfold gevreyRadius
  have h1 : t * γ < τ₀ := (lt_div_iff₀ hγ).mp ht
  linarith

/-- T12: Strict antitonicity of the Gevrey radius in time for `gamma > 0`. -/
theorem gevrey_radius_strict_antitone (τ₀ γ t₁ t₂ : ℝ) (hγ : 0 < γ) (ht : t₁ < t₂) :
    gevreyRadius τ₀ γ t₂ < gevreyRadius τ₀ γ t₁ := by
  unfold gevreyRadius
  nlinarith

/-- T13: Gevrey weight positivity and monotonicity in radius (`tau1 <= tau2`, `k >= 0`). -/
theorem gevrey_weight_pos_and_monotone (τ₁ τ₂ k : ℝ) (hk : 0 ≤ k) (hτ : τ₁ ≤ τ₂) :
    0 < gevreyWeight τ₁ k ∧ gevreyWeight τ₁ k ≤ gevreyWeight τ₂ k := by
  unfold gevreyWeight
  refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
  nlinarith

/-- T14: Exact Gevrey weight step contraction `exp(tau(t2) * k) = exp(-gamma * (t2 - t1) * k) * exp(tau(t1) * k)`. -/
theorem gevrey_weight_contraction_factor (τ₀ γ t₁ t₂ k : ℝ) :
    gevreyWeight (gevreyRadius τ₀ γ t₂) k =
      Real.exp (-(γ * (t₂ - t₁) * k)) * gevreyWeight (gevreyRadius τ₀ γ t₁) k := by
  unfold gevreyWeight gevreyRadius
  rw [← Real.exp_add]
  congr 1
  ring

/-- T15: Cauchy–Kowalevski / Morisse derivative-loss control: for `delta > 0`, `k * exp(-delta * k) <= 1 / delta`. -/
theorem gevrey_radius_loss_controls_derivative (δ k : ℝ) (hδ : 0 < δ) :
    k * Real.exp (-(δ * k)) ≤ 1 / δ := by
  have h1 : δ * k + 1 ≤ Real.exp (δ * k) := Real.add_one_le_exp (δ * k)
  have h2 : δ * k ≤ Real.exp (δ * k) := by linarith
  have hpos : 0 < Real.exp (-(δ * k)) := Real.exp_pos _
  have hmul : Real.exp (δ * k) * Real.exp (-(δ * k)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 : (δ * k) * Real.exp (-(δ * k)) ≤ 1 := by
    have hstep := mul_le_mul_of_nonneg_right h2 hpos.le
    linarith
  have hcomm : (k * Real.exp (-(δ * k))) * δ = (δ * k) * Real.exp (-(δ * k)) := by ring
  rw [le_div_iff₀ hδ]
  linarith

/-- T16: Nonnegativity of the finite-mode Gevrey–Sobolev weighted energy for `lam_i >= 0`. -/
theorem gevrey_sobolev_norm_sq_nonneg {N : ℕ} (m : ℕ) (τ : ℝ)
    (lam μ u : Fin N → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    0 ≤ gevreySobolevNormSq m τ lam μ u := by
  unfold gevreySobolevNormSq
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 : 0 ≤ (1 + lam i) ^ m := pow_nonneg (by linarith [hlam i]) m
  have h2 : 0 ≤ Real.exp (2 * τ * μ i) := (Real.exp_pos _).le
  have h3 : 0 ≤ (u i) ^ 2 := sq_nonneg _
  exact mul_nonneg (mul_nonneg h1 h2) h3

/-- T17: Monotonicity of finite-mode Gevrey–Sobolev energy under radius contraction `tau2 <= tau1`. -/
theorem gevrey_sobolev_radius_monotone {N : ℕ} (m : ℕ) (τ₁ τ₂ : ℝ)
    (lam μ u : Fin N → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hμ : ∀ i, 0 ≤ μ i) (hτ : τ₂ ≤ τ₁) :
    gevreySobolevNormSq m τ₂ lam μ u ≤ gevreySobolevNormSq m τ₁ lam μ u := by
  unfold gevreySobolevNormSq
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : 0 ≤ (1 + lam i) ^ m := pow_nonneg (by linarith [hlam i]) m
  have h3 : 0 ≤ (u i) ^ 2 := sq_nonneg _
  have hexp : Real.exp (2 * τ₂ * μ i) ≤ Real.exp (2 * τ₁ * μ i) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hμ i]
  have hmid := mul_le_mul_of_nonneg_left hexp h1
  exact mul_le_mul_of_nonneg_right hmid h3

/-- T18: Koshelev–Melichev–Rachwal quadratic curvature positivity `0 <= b_C * C^2 + b_R * R^2` for `b_C, b_R >= 0`. -/
theorem kmr_quadratic_curvature_nonneg (bC bR C R : ℝ) (hC : 0 ≤ bC) (hR : 0 ≤ bR) :
    0 ≤ kmrCurvatureDensity bC bR C R := by
  unfold kmrCurvatureDensity
  have t1 : 0 ≤ bC * C ^ 2 := mul_nonneg hC (sq_nonneg C)
  have t2 : 0 ≤ bR * R ^ 2 := mul_nonneg hR (sq_nonneg R)
  linarith

/-- T19: Strict definiteness: for `b_C > 0, b_R > 0`, `b_C * C^2 + b_R * R^2 = 0 <-> C = 0 /\ R = 0`. -/
theorem kmr_curvature_zero_iff_weyl_ricci_zero (bC bR C R : ℝ) (hC : 0 < bC) (hR : 0 < bR) :
    kmrCurvatureDensity bC bR C R = 0 ↔ C = 0 ∧ R = 0 := by
  unfold kmrCurvatureDensity
  constructor
  · intro hzero
    have t1 : 0 ≤ bC * C ^ 2 := mul_nonneg hC.le (sq_nonneg C)
    have t2 : 0 ≤ bR * R ^ 2 := mul_nonneg hR.le (sq_nonneg R)
    have hbC2 : bC * C ^ 2 = 0 := by linarith
    have hbR2 : bR * R ^ 2 = 0 := by linarith
    have hC2 : C ^ 2 = 0 := (mul_eq_zero.mp hbC2).resolve_left hC.ne'
    have hR2 : R ^ 2 = 0 := (mul_eq_zero.mp hbR2).resolve_left hR.ne'
    exact ⟨sq_eq_zero_iff.mp hC2, sq_eq_zero_iff.mp hR2⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- T20: Combined Tier II.A Barvinsky–Morisse–KMR synthesis theorem. -/
theorem tier2a_heat_kernel_gevrey_synthesis (ξ δ k bC bR C R : ℝ)
    (hξ : 0 < ξ) (hδ : 0 < δ) (hC : 0 ≤ bC) (hR : 0 ≤ bR) :
    0 < barvinskyUvMajorant ξ ∧
    barvinskyUvMajorant ξ < 4 / ξ ∧
    k * Real.exp (-(δ * k)) ≤ 1 / δ ∧
    0 ≤ kmrCurvatureDensity bC bR C R := by
  have ⟨h1, h2⟩ := barvinsky_uv_majorant_strict_lt_four_over_xi ξ hξ
  exact ⟨h1, h2, gevrey_radius_loss_controls_derivative δ k hδ,
         kmr_quadratic_curvature_nonneg bC bR C R hC hR⟩


/-! ### 4. Step E Axiom Verification Gate -/

#print axioms barvinsky_alpha_quad_nonneg
#print axioms barvinsky_alpha_quad_le_quarter
#print axioms barvinsky_alpha_quad_symmetry
#print axioms barvinsky_alpha_lower_half_left
#print axioms barvinsky_alpha_lower_half_right
#print axioms barvinsky_kernel_pos_and_le_one
#print axioms barvinsky_kernel_antitone_in_xi
#print axioms barvinsky_kernel_dominated_by_tent_left
#print axioms barvinsky_uv_majorant_strict_lt_four_over_xi
#print axioms barvinsky_ir_taylor_coefficients_exact
#print axioms gevrey_radius_pos_before_horizon
#print axioms gevrey_radius_strict_antitone
#print axioms gevrey_weight_pos_and_monotone
#print axioms gevrey_weight_contraction_factor
#print axioms gevrey_radius_loss_controls_derivative
#print axioms gevrey_sobolev_norm_sq_nonneg
#print axioms gevrey_sobolev_radius_monotone
#print axioms kmr_quadratic_curvature_nonneg
#print axioms kmr_curvature_zero_iff_weyl_ricci_zero
#print axioms tier2a_heat_kernel_gevrey_synthesis

end UHFT.TrackII.NonlocalHeatKernelGevrey
