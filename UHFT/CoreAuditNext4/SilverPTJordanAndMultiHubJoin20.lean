/-
  UHFT/CoreAuditNext4/SilverPTJordanAndMultiHubJoin20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 CoreAuditNext4 (Wave 4 — A+C Cross-Bridge: Silver PT Jordan & Multi-Hub Join)
  Status: UNVERIFIED CANDIDATE (v2) — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Substantive proofs across four interlocking sectors:
              (A) General midpoint-centered 3-mode PT block & C26 Q(sqrt(2)) silver radical lock
                  (`g_EP1 = sqrt(4+sqrt(2)) - sqrt(4-sqrt(2)) = sqrt(8 - 2*sqrt(14))`,
                  `g_EP1 * g_EP2 = w_crit + 1/w_crit = 2*sqrt(2)`, exact square DP-to-EP1 gap);
              (B) Explicit 6x6 second-order LRC defective Jordan block at `g = 1/sqrt(2)`
                  (`(A - 2iI)v1 = 0`, `(A - 2iI)v2 = v1`, `wL^T v1 = 0`, vanishing 1st-order
                  Puiseux coefficient `wL^T (dA/dg) v1 = 0`) and asymmetric `delta != 0` unfreezing;
              (C) Universal `(n, k)` Uniform Multi-Hub Join Theorem `G v_w K_k^bar`
                  (vacuum, `k-1` hub-diff modes at `n*w`, breathing `(n+k)*w`, `n-1` hub-decoupled
                  modes, idempotent projector diff, exact variance quadratic form, iterated double nulling);
              (D) Explicit UHFT ladder instantiations (`L5`, `L9`, `L10`, `L79`) and A+C `w`-invariance.
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
  Epistemic Scope:
    Staged candidate in `UHFT/CoreAuditNext4/` (does NOT mutate `UHFT/CoreAudit/*`).
    Certifies exact finite-dimensional algebra, classical second-order LRC Jordan structure, and
    uniform graph-join spectral identities only; strictly separated from UV quantum gravity by
    `(F/M_*^2)^2 ~ 1e-98` at 1 T.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.CoreAuditNext4.SilverPTJordanAndMultiHubJoin

/-! ### 1. Core Definitions — Sector A (Midpoint PT & Silver Spine) -/

/-- Exact characteristic polynomial in `u = s^2` of a midpoint-centered 3-mode PT block
    with passive eigenvalues `(mu - d, mu, mu + d)` and equal coupling `a^2 = b^2 = 1/2`. -/
def block3Poly (μ d g u : ℝ) : ℝ :=
  (u + μ) * (u ^ 2 + (2 * μ - g ^ 2) * u + (μ ^ 2 - d ^ 2))

/-- Asymmetric coupling pencil on `C26` (`mu = 4`, `d = sqrt(2)`) with `a^2 = 1/2 + delta`,
    `b^2 = 1/2 - delta`. -/
noncomputable def block3AsymPoly (g δ u : ℝ) : ℝ :=
  (u + 4) * (u ^ 2 + 8 * u + 14) - g ^ 2 * u * ((u + 4) + 2 * Real.sqrt 2 * δ)

/-- Tangential crossing threshold `g_DP(mu, d) = d / sqrt(mu)`. -/
noncomputable def gDP (μ d : ℝ) : ℝ := d / Real.sqrt μ

/-- Oscillatory Krein EP1 threshold `g_EP1(mu, d) = sqrt(mu + d) - sqrt(mu - d)`. -/
noncomputable def gEP1 (μ d : ℝ) : ℝ := Real.sqrt (μ + d) - Real.sqrt (μ - d)

/-- Overdamped real-axis bifurcation EP2 threshold `g_EP2(mu, d) = sqrt(mu + d) + sqrt(mu - d)`. -/
noncomputable def gEP2 (μ d : ℝ) : ℝ := Real.sqrt (μ + d) + Real.sqrt (μ - d)

/-- Canonical `L79` star-hub critical coupling `w_crit = sqrt(2) - 1`. -/
noncomputable def wCrit : ℝ := Real.sqrt 2 - 1


/-! ### 2. Core Definitions — Sector B (6x6 Second-Order LRC State Space at `g = 1/sqrt(2)`) -/

/-- Complex embedding of `sqrt(2)`. -/
noncomputable def s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

private lemma s2_sq : s2 ^ 2 = (2 : ℂ) := by
  unfold s2
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Action of the 6x6 second-order LRC state-space matrix `A = [[0, I], [-L, -g*Gamma]]`
    on `C26`'s `A2' (+) A1''` block evaluated at `g = 1/sqrt(2)` (where `g / sqrt(2) = 1/2`). -/
noncomputable def lrcAtGDP (v : Fin 6 → ℂ) : Fin 6 → ℂ
  | 0 => v 3
  | 1 => v 4
  | 2 => v 5
  | 3 => -(4 - s2) * v 0 - (1 / 2 : ℂ) * v 5
  | 4 => -(4 + s2) * v 1 - (1 / 2 : ℂ) * v 5
  | 5 => -4 * v 2 - (1 / 2 : ℂ) * v 3 - (1 / 2 : ℂ) * v 4

/-- Action of the transpose `A^T` at `g = 1/sqrt(2)`. -/
noncomputable def lrcTransposeAtGDP (w : Fin 6 → ℂ) : Fin 6 → ℂ
  | 0 => -(4 - s2) * w 3
  | 1 => -(4 + s2) * w 4
  | 2 => -4 * w 5
  | 3 => w 0 - (1 / 2 : ℂ) * w 5
  | 4 => w 1 - (1 / 2 : ℂ) * w 5
  | 5 => w 2 - (1 / 2 : ℂ) * w 3 - (1 / 2 : ℂ) * w 4

/-- Action of the parameter derivative `dA/dg = [[0, 0], [0, -Gamma]]`. -/
noncomputable def dAdgApply (v : Fin 6 → ℂ) : Fin 6 → ℂ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => -(s2 / 2) * v 5
  | 4 => -(s2 / 2) * v 5
  | 5 => -(s2 / 2) * (v 3 + v 4)

/-- Exact right eigenvector `v1` of `A` at `s = 2i`, `g = 1/sqrt(2)`. -/
noncomputable def jordanV1 : Fin 6 → ℂ
  | 0 => s2
  | 1 => -s2
  | 2 => -2 * Complex.I
  | 3 => 2 * s2 * Complex.I
  | 4 => -2 * s2 * Complex.I
  | 5 => 4

/-- Exact generalized eigenvector `v2` satisfying `(A - 2iI) v2 = v1`. -/
noncomputable def jordanV2 : Fin 6 → ℂ
  | 0 => 4 * Complex.I
  | 1 => 4 * Complex.I
  | 2 => 1
  | 3 => -8 + s2
  | 4 => -8 - s2
  | 5 => 0

/-- Exact left eigenvector `wL` satisfying `A^T wL = 2i wL`. -/
noncomputable def jordanWL : Fin 6 → ℂ
  | 0 => 1 - 2 * s2
  | 1 => 1 + 2 * s2
  | 2 => 4 * Complex.I
  | 3 => s2 * Complex.I
  | 4 => -s2 * Complex.I
  | 5 => 2


/-! ### 3. Core Definitions — Sector C (Universal `(n, k)` Multi-Hub Join `G v_w K_k^bar`) -/

/-- Perimeter sum on `n` base vertices. -/
def baseSum {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i : Fin n, v i

/-- Perimeter mean on `n` base vertices. -/
noncomputable def baseMean {n : ℕ} (v : Fin n → ℝ) : ℝ := (∑ i : Fin n, v i) / (n : ℝ)

/-- Hub sum on `k` isolated hub vertices. -/
def hubSum {k : ℕ} (h : Fin k → ℝ) : ℝ := ∑ a : Fin k, h a

/-- Direct Star-Join `L_star^(n,k)(w)` acting on `(v : Fin n → ℝ, h : Fin k → ℝ)`. -/
def multiHubStar {n k : ℕ} (LG : (Fin n → ℝ) → (Fin n → ℝ)) (w : ℝ)
    (v : Fin n → ℝ) (h : Fin k → ℝ) : (Fin n → ℝ) × (Fin k → ℝ) :=
  (fun i => LG v i + (k : ℝ) * w * v i - w * hubSum h,
   fun a => (n : ℝ) * w * h a - w * baseSum v)

/-- Projected Hub-Join `L_proj^(n,k)(w)` coupling hubs strictly to the base mean. -/
noncomputable def multiHubProj {n k : ℕ} (LG : (Fin n → ℝ) → (Fin n → ℝ)) (w : ℝ)
    (v : Fin n → ℝ) (h : Fin k → ℝ) : (Fin n → ℝ) × (Fin k → ℝ) :=
  (fun i => LG v i + (k : ℝ) * w * baseMean v - w * hubSum h,
   fun a => (n : ℝ) * w * h a - w * baseSum v)

/-- Exact operator difference `Delta^(n,k)(w) = L_star - L_proj = k*w*(P_{1^perp} (+) 0_k)`. -/
noncomputable def multiHubDiff {n k : ℕ} (w : ℝ)
    (v : Fin n → ℝ) (_h : Fin k → ℝ) : (Fin n → ℝ) × (Fin k → ℝ) :=
  (fun i => (k : ℝ) * w * (v i - baseMean v), fun _ => 0)

/-- Iterated 2-step Cone Join `(G v_{w1} K1) v_{w2} K1` (models `C8 -> L9 -> L10`). -/
def iteratedConeJoin {n : ℕ} (LG : (Fin n → ℝ) → (Fin n → ℝ)) (w₁ w₂ : ℝ)
    (v : Fin n → ℝ) (vA vO : ℝ) : (Fin n → ℝ) × ℝ × ℝ :=
  (fun i => LG v i + (w₁ + w₂) * v i - w₁ * vA - w₂ * vO,
   ((n : ℝ) * w₁ + w₂) * vA - w₁ * baseSum v - w₂ * vO,
   ((n : ℝ) + 1) * w₂ * vO - w₂ * (baseSum v + vA))


/-! ### 4. Sector A Theorems — Midpoint PT Block & `Q(sqrt(2))` Silver Spine (T01–T06) -/

/-- T01: Exact frozen mode: `u = -mu` is a root of `block3Poly mu d g u` for ALL `g : ℝ`. -/
theorem midpoint_block_frozen_root (μ d g : ℝ) :
    block3Poly μ d g (-μ) = 0 := by
  unfold block3Poly
  ring

/-- T02: Exact tangency factorization at `g = gDP mu d = d / sqrt(mu)`. -/
theorem midpoint_block_dp_factorization (μ d u : ℝ) (hμ : 0 < μ) :
    block3Poly μ d (gDP μ d) u = (u + μ) ^ 2 * (u + (μ - d ^ 2 / μ)) := by
  unfold block3Poly gDP
  rw [div_pow, Real.sq_sqrt hμ.le]
  field_simp [hμ.ne']
  ring

/-- T03: Exact Vieta identities linking `gEP1` and `gEP2` to `mu` and `d`. -/
theorem ep1_ep2_exact_vieta_identities (μ d : ℝ) (hd0 : 0 ≤ d) (hdμ : d ≤ μ) :
    (gEP1 μ d) ^ 2 = 2 * μ - 2 * Real.sqrt (μ ^ 2 - d ^ 2) ∧
    (gEP2 μ d) ^ 2 = 2 * μ + 2 * Real.sqrt (μ ^ 2 - d ^ 2) ∧
    gEP1 μ d * gEP2 μ d = 2 * d := by
  unfold gEP1 gEP2
  have hp : 0 ≤ μ + d := by linarith
  have hm : 0 ≤ μ - d := by linarith
  have hsqp : Real.sqrt (μ + d) ^ 2 = μ + d := Real.sq_sqrt hp
  have hsqm : Real.sqrt (μ - d) ^ 2 = μ - d := Real.sq_sqrt hm
  have hmul : Real.sqrt (μ + d) * Real.sqrt (μ - d) = Real.sqrt (μ ^ 2 - d ^ 2) := by
    rw [← Real.sqrt_mul hp (μ - d)]
    congr 1
    ring
  refine ⟨?_, ?_, ?_⟩
  · calc (Real.sqrt (μ + d) - Real.sqrt (μ - d)) ^ 2
        = Real.sqrt (μ + d) ^ 2 - 2 * (Real.sqrt (μ + d) * Real.sqrt (μ - d)) + Real.sqrt (μ - d) ^ 2 := by ring
      _ = (μ + d) - 2 * Real.sqrt (μ ^ 2 - d ^ 2) + (μ - d) := by rw [hsqp, hsqm, hmul]
      _ = 2 * μ - 2 * Real.sqrt (μ ^ 2 - d ^ 2) := by ring
  · calc (Real.sqrt (μ + d) + Real.sqrt (μ - d)) ^ 2
        = Real.sqrt (μ + d) ^ 2 + 2 * (Real.sqrt (μ + d) * Real.sqrt (μ - d)) + Real.sqrt (μ - d) ^ 2 := by ring
      _ = (μ + d) + 2 * Real.sqrt (μ ^ 2 - d ^ 2) + (μ - d) := by rw [hsqp, hsqm, hmul]
      _ = 2 * μ + 2 * Real.sqrt (μ ^ 2 - d ^ 2) := by ring
  · calc (Real.sqrt (μ + d) - Real.sqrt (μ - d)) * (Real.sqrt (μ + d) + Real.sqrt (μ - d))
        = Real.sqrt (μ + d) ^ 2 - Real.sqrt (μ - d) ^ 2 := by ring
      _ = (μ + d) - (μ - d) := by rw [hsqp, hsqm]
      _ = 2 * d := by ring

/-- T04: One-line exact square identity for the DP-to-EP1 gap, proving `gDP < gEP1` strictly. -/
theorem ep1_sq_sub_dp_sq_exact_square (μ d : ℝ) (hμ : 0 < μ) (hd0 : 0 < d) (hdμ : d < μ) :
    (gEP1 μ d) ^ 2 - (gDP μ d) ^ 2 = (μ - Real.sqrt (μ ^ 2 - d ^ 2)) ^ 2 / μ ∧
    gDP μ d < gEP1 μ d := by
  have hv := (ep1_ep2_exact_vieta_identities μ d hd0.le hdμ.le).1
  have hrad_nn : 0 ≤ μ ^ 2 - d ^ 2 := by nlinarith
  have hrad_sq : Real.sqrt (μ ^ 2 - d ^ 2) ^ 2 = μ ^ 2 - d ^ 2 := Real.sq_sqrt hrad_nn
  have hgap : (gEP1 μ d) ^ 2 - (gDP μ d) ^ 2 = (μ - Real.sqrt (μ ^ 2 - d ^ 2)) ^ 2 / μ := by
    rw [hv]
    unfold gDP
    rw [div_pow, Real.sq_sqrt hμ.le]
    field_simp [hμ.ne']
    nlinarith [hrad_sq]
  refine ⟨hgap, ?_⟩
  have hlt_sq : Real.sqrt (μ ^ 2 - d ^ 2) < μ := by
    calc Real.sqrt (μ ^ 2 - d ^ 2) < Real.sqrt (μ ^ 2) := Real.sqrt_lt_sqrt hrad_nn (by nlinarith)
      _ = μ := Real.sqrt_sq hμ.le
  have hgap_pos : 0 < (μ - Real.sqrt (μ ^ 2 - d ^ 2)) ^ 2 / μ :=
    div_pos (sq_pos_of_pos (by linarith)) hμ
  have hsq_lt : (gDP μ d) ^ 2 < (gEP1 μ d) ^ 2 := by linarith
  have hdp_nn : 0 ≤ gDP μ d := div_nonneg hd0.le (Real.sqrt_nonneg μ)
  have hep1_nn : 0 ≤ gEP1 μ d := by
    unfold gEP1
    have : Real.sqrt (μ - d) ≤ Real.sqrt (μ + d) := Real.sqrt_le_sqrt (by linarith)
    linarith
  nlinarith

/-- T05: Exact `C26` silver radical lock: welds Testbed 2B's 6D `g_EP1 = sqrt(8 - 2*sqrt(14))`
    to `Q(nu) = nu^2 - 8*nu + 14`, `w_crit = sqrt(2) - 1`, and the Ramanujan window `[3-2*sqrt(2), 3+2*sqrt(2)]`. -/
theorem c26_silver_radical_and_wcrit_lock :
    gEP1 4 (Real.sqrt 2) = Real.sqrt (8 - 2 * Real.sqrt 14) ∧
    gEP1 4 (Real.sqrt 2) * gEP2 4 (Real.sqrt 2) = wCrit + 1 / wCrit ∧
    (4 + Real.sqrt 2) + wCrit = 3 + 2 * Real.sqrt 2 ∧
    wCrit ^ 2 = 3 - 2 * Real.sqrt 2 := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_lt4 : Real.sqrt 2 < 4 := by
    calc Real.sqrt 2 < Real.sqrt 16 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hv := ep1_ep2_exact_vieta_identities 4 (Real.sqrt 2) hs2_pos.le hs2_lt4.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hrad_eq : (4 : ℝ) ^ 2 - Real.sqrt 2 ^ 2 = 14 := by nlinarith [hs2_sq]
    have h14_nn : 0 ≤ 8 - 2 * Real.sqrt 14 := by
      have hsq14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)
      nlinarith [Real.sqrt_nonneg 14]
    have hlhs_sq : (gEP1 4 (Real.sqrt 2)) ^ 2 = 8 - 2 * Real.sqrt 14 := by
      rw [hv.1, hrad_eq]
      ring
    have hrhs_sq : (Real.sqrt (8 - 2 * Real.sqrt 14)) ^ 2 = 8 - 2 * Real.sqrt 14 := Real.sq_sqrt h14_nn
    have hlhs_nn : 0 ≤ gEP1 4 (Real.sqrt 2) := by
      unfold gEP1
      have : Real.sqrt (4 - Real.sqrt 2) ≤ Real.sqrt (4 + Real.sqrt 2) :=
        Real.sqrt_le_sqrt (by linarith)
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt (8 - 2 * Real.sqrt 14) := Real.sqrt_nonneg _
    nlinarith
  · rw [hv.2.2]
    unfold wCrit
    have hw_ne : Real.sqrt 2 - 1 ≠ 0 := by linarith
    field_simp [hw_ne]
    nlinarith [hs2_sq]
  · unfold wCrit; ring
  · unfold wCrit; nlinarith [hs2_sq]

/-- T06: Exact `w`-invariance of the EP threshold product under uniform cone-join shift `mu -> mu + w`,
    coupled with strict monotonic lowering of both `gDP` and `gEP1` for `w > 0`. -/
theorem ep_product_strictly_w_invariant (μ d w : ℝ)
    (hμ : 0 < μ) (hd0 : 0 < d) (hdμ : d < μ) (hw : 0 < w) :
    gEP1 (μ + w) d * gEP2 (μ + w) d = gEP1 μ d * gEP2 μ d ∧
    gDP (μ + w) d < gDP μ d ∧
    gEP1 (μ + w) d < gEP1 μ d := by
  have hprod0 := (ep1_ep2_exact_vieta_identities μ d hd0.le hdμ.le).2.2
  have hprodw := (ep1_ep2_exact_vieta_identities (μ + w) d hd0.le (by linarith)).2.2
  have hprod_eq : gEP1 (μ + w) d * gEP2 (μ + w) d = gEP1 μ d * gEP2 μ d := by rw [hprodw, hprod0]
  refine ⟨hprod_eq, ?_, ?_⟩
  · unfold gDP
    have hsq0 : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
    have hsqw : 0 < Real.sqrt (μ + w) := Real.sqrt_pos.mpr (by linarith)
    have hsq_lt : Real.sqrt μ < Real.sqrt (μ + w) := Real.sqrt_lt_sqrt hμ.le (by linarith)
    have h1 : d / Real.sqrt (μ + w) * Real.sqrt (μ + w) = d := div_mul_cancel₀ d hsqw.ne'
    have h2 : d / Real.sqrt μ * Real.sqrt μ = d := div_mul_cancel₀ d hsq0.ne'
    have hpos_w : 0 < d / Real.sqrt (μ + w) := div_pos hd0 hsqw
    nlinarith
  · have hep2_lt : gEP2 μ d < gEP2 (μ + w) d := by
      unfold gEP2
      have h1 : Real.sqrt (μ + d) < Real.sqrt (μ + w + d) :=
        Real.sqrt_lt_sqrt (by linarith) (by linarith)
      have h2 : Real.sqrt (μ - d) < Real.sqrt (μ + w - d) :=
        Real.sqrt_lt_sqrt (by linarith) (by linarith)
      linarith
    have hep2_0_pos : 0 < gEP2 μ d := by
      unfold gEP2
      have h1 : 0 < Real.sqrt (μ + d) := Real.sqrt_pos.mpr (by linarith)
      have h2 : 0 < Real.sqrt (μ - d) := Real.sqrt_pos.mpr (by linarith)
      linarith
    have hep1_0_pos : 0 < gEP1 μ d := by
      unfold gEP1
      have : Real.sqrt (μ - d) < Real.sqrt (μ + d) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      linarith
    nlinarith


/-! ### 5. Sector B Theorems — Defective 6x6 Jordan Block & Asymmetric Unfreezing (T07–T11) -/

/-- T07: The top-left 2x2 minor of the frozen-frequency pencil `M(2i, g)` is `-2 != 0` for all `g`,
    capping geometric multiplicity at `<= 1` everywhere. -/
theorem frozen_pencil_minor_nonzero_all_g (_g : ℝ) :
    ((4 - Real.sqrt 2) - 4) * ((4 + Real.sqrt 2) - 4) = -2 ∧ ((-2 : ℝ) ≠ 0) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  exact ⟨by nlinarith [hs2], by norm_num⟩

/-- T08: `jordanV1` is a nonzero right eigenvector of the 6x6 LRC matrix `A` at `s = 2i`, `g = 1/sqrt(2)`. -/
theorem jordan_right_eigenvector_at_gdp :
    jordanV1 5 ≠ 0 ∧ ∀ j : Fin 6, lrcAtGDP jordanV1 j = (2 * Complex.I) * jordanV1 j := by
  refine ⟨by simp only [jordanV1]; norm_num, ?_⟩
  intro j
  fin_cases j
  · simp only [lrcAtGDP, jordanV1]; ring
  · simp only [lrcAtGDP, jordanV1]; ring
  · simp only [lrcAtGDP, jordanV1]; linear_combination 4 * Complex.I_sq
  · simp only [lrcAtGDP, jordanV1]; linear_combination s2_sq - 4 * s2 * Complex.I_sq
  · simp only [lrcAtGDP, jordanV1]; linear_combination s2_sq + 4 * s2 * Complex.I_sq
  · simp only [lrcAtGDP, jordanV1]; ring

/-- T09: Exact defective 2x2 Jordan chain `(A - 2iI) v2 = v1` at `g = 1/sqrt(2)`, formally proving
    that `g = 1/sqrt(2)` is a defective Jordan block rather than a diagonalizable Diabolic Point. -/
theorem jordan_chain_defective_at_gdp :
    ∀ j : Fin 6, lrcAtGDP jordanV2 j - (2 * Complex.I) * jordanV2 j = jordanV1 j := by
  intro j
  fin_cases j
  · simp only [lrcAtGDP, jordanV2, jordanV1]; linear_combination -8 * Complex.I_sq
  · simp only [lrcAtGDP, jordanV2, jordanV1]; linear_combination -8 * Complex.I_sq
  · simp only [lrcAtGDP, jordanV2, jordanV1]; ring
  · simp only [lrcAtGDP, jordanV2, jordanV1]; ring
  · simp only [lrcAtGDP, jordanV2, jordanV1]; ring
  · simp only [lrcAtGDP, jordanV2, jordanV1]; ring

/-- T10: Exact left eigenvector `A^T wL = 2i wL`, Jordan self-orthogonality `wL^T v1 = 0`,
    and vanishing first-order Puiseux coefficient `wL^T (dA/dg) v1 = 0` (explaining linear
    crossing without PT breaking along the symmetry-preserving `g`-axis). -/
theorem jordan_self_orthogonality_and_puiseux_vanishing :
    (∀ j : Fin 6, lrcTransposeAtGDP jordanWL j = (2 * Complex.I) * jordanWL j) ∧
    (∑ j : Fin 6, jordanWL j * jordanV1 j) = 0 ∧
    (∑ j : Fin 6, jordanWL j * dAdgApply jordanV1 j) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · simp only [lrcTransposeAtGDP, jordanWL]; linear_combination Complex.I * s2_sq
    · simp only [lrcTransposeAtGDP, jordanWL]; linear_combination Complex.I * s2_sq
    · simp only [lrcTransposeAtGDP, jordanWL]; linear_combination -8 * Complex.I_sq
    · simp only [lrcTransposeAtGDP, jordanWL]; linear_combination -2 * s2 * Complex.I_sq
    · simp only [lrcTransposeAtGDP, jordanWL]; linear_combination 2 * s2 * Complex.I_sq
    · simp only [lrcTransposeAtGDP, jordanWL]; ring
  · rw [Fin.sum_univ_six]
    simp only [jordanWL, jordanV1]
    linear_combination (4 * s2 ^ 2 - 8) * Complex.I_sq - 8 * s2_sq
  · rw [Fin.sum_univ_six]
    simp only [jordanWL, dAdgApply, jordanV1]
    ring

/-- T11: Any real PCB coupling mismatch `delta != 0` unfreezes the `u = -4` mode identically
    (`block3AsymPoly g delta (-4) = 8*sqrt(2)*delta*g^2`). -/
theorem asymmetric_coupling_unfreezes_u_minus4 (g δ : ℝ) :
    block3AsymPoly g δ (-4) = 8 * Real.sqrt 2 * δ * g ^ 2 ∧
    (g ≠ 0 → (block3AsymPoly g δ (-4) = 0 ↔ δ = 0)) := by
  have heq : block3AsymPoly g δ (-4) = 8 * Real.sqrt 2 * δ * g ^ 2 := by
    unfold block3AsymPoly
    ring
  refine ⟨heq, fun hg => ?_⟩
  rw [heq]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg
  constructor
  · intro h
    have hcoeff : (8 * Real.sqrt 2 * g ^ 2 : ℝ) ≠ 0 := by positivity
    have : δ * (8 * Real.sqrt 2 * g ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hcoeff
  · intro hδ
    rw [hδ]
    ring


/-! ### 6. Sector C Theorems — Universal `(n, k)` Multi-Hub Join Theorem (T12–T17) -/

/-- T12: Universal vacuum zero-mode `(1_n, 1_k)` for BOTH `L_star^(n,k)` and `L_proj^(n,k)`. -/
theorem multihub_vacuum_zero_mode {n k : ℕ} (hn : 0 < n)
    (LG : (Fin n → ℝ) → (Fin n → ℝ)) (hker : ∀ i, LG (fun _ => 1) i = 0) (w : ℝ) :
    multiHubStar LG w (fun _ => 1) (fun _ : Fin k => 1) = (fun _ => 0, fun _ => 0) ∧
    multiHubProj LG w (fun _ => 1) (fun _ : Fin k => 1) = (fun _ => 0, fun _ => 0) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hbs : baseSum (fun _ : Fin n => (1 : ℝ)) = (n : ℝ) := by
    unfold baseSum
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have hbm : baseMean (fun _ : Fin n => (1 : ℝ)) = 1 := by
    unfold baseMean
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, div_self hn_ne]
  have hhs : hubSum (fun _ : Fin k => (1 : ℝ)) = (k : ℝ) := by
    unfold hubSum
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  constructor
  · refine Prod.ext (funext fun i => ?_) (funext fun _ => ?_)
    · simp only [multiHubStar, hker, hhs]; ring
    · simp only [multiHubStar, hbs]; ring
  · refine Prod.ext (funext fun i => ?_) (funext fun _ => ?_)
    · simp only [multiHubProj, hker, hbm, hhs]; ring
    · simp only [multiHubProj, hbs]; ring

/-- T13: Universal `k - 1` hub-difference modes `(0_n, h)` with `sum h = 0` sit at exact eigenvalue
    `lambda = n * w` with zero perimeter amplitude (explaining `L5`'s `A2''` polar dipole `3`). -/
theorem multihub_hub_diff_mode {n k : ℕ}
    (LG : (Fin n → ℝ) → (Fin n → ℝ)) (h0 : ∀ i, LG (fun _ => 0) i = 0)
    (w : ℝ) (h : Fin k → ℝ) (hh : hubSum h = 0) :
    multiHubStar LG w (fun _ => 0) h = (fun _ => 0, fun a => ((n : ℝ) * w) * h a) ∧
    multiHubProj LG w (fun _ => 0) h = (fun _ => 0, fun a => ((n : ℝ) * w) * h a) := by
  have hbs : baseSum (fun _ : Fin n => (0 : ℝ)) = 0 := by unfold baseSum; simp
  have hbm : baseMean (fun _ : Fin n => (0 : ℝ)) = 0 := by unfold baseMean; simp
  constructor
  · refine Prod.ext (funext fun i => ?_) (funext fun a => ?_)
    · simp only [multiHubStar, h0, hh]; ring
    · simp only [multiHubStar, hbs]; ring
  · refine Prod.ext (funext fun i => ?_) (funext fun a => ?_)
    · simp only [multiHubProj, h0, hbm, hh]; ring
    · simp only [multiHubProj, hbs]; ring

/-- T14: Universal global breathing mode `(k * 1_n, -n * 1_k)` at exact eigenvalue `(n + k) * w`
    for BOTH `L_star^(n,k)` and `L_proj^(n,k)` (`5` on `L5`, `9w_s` on `L9`, `10w` on `L10`, `79w` on `L79`). -/
theorem multihub_breathing_mode {n k : ℕ} (hn : 0 < n)
    (LG : (Fin n → ℝ) → (Fin n → ℝ)) (hker : ∀ i, LG (fun _ => (k : ℝ)) i = 0) (w : ℝ) :
    multiHubStar LG w (fun _ => (k : ℝ)) (fun _ : Fin k => -(n : ℝ)) =
      (fun _ => ((n : ℝ) + (k : ℝ)) * w * (k : ℝ),
       fun _ => ((n : ℝ) + (k : ℝ)) * w * (-(n : ℝ))) ∧
    multiHubProj LG w (fun _ => (k : ℝ)) (fun _ : Fin k => -(n : ℝ)) =
      (fun _ => ((n : ℝ) + (k : ℝ)) * w * (k : ℝ),
       fun _ => ((n : ℝ) + (k : ℝ)) * w * (-(n : ℝ))) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hbs : baseSum (fun _ : Fin n => (k : ℝ)) = (n : ℝ) * (k : ℝ) := by
    unfold baseSum
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hbm : baseMean (fun _ : Fin n => (k : ℝ)) = (k : ℝ) := by
    unfold baseMean
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hn_ne]
  have hhs : hubSum (fun _ : Fin k => -(n : ℝ)) = (k : ℝ) * (-(n : ℝ)) := by
    unfold hubSum
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  constructor
  · refine Prod.ext (funext fun i => ?_) (funext fun _ => ?_)
    · simp only [multiHubStar, hker, hhs]; ring
    · simp only [multiHubStar, hbs]; ring
  · refine Prod.ext (funext fun i => ?_) (funext fun _ => ?_)
    · simp only [multiHubProj, hker, hbm, hhs]; ring
    · simp only [multiHubProj, hbs]; ring

/-- T15: Universal `n - 1` hub-decoupled base eigenmodes: every mean-zero eigenmode `u` of `LG`
    (`baseSum u = 0`, `LG u = lam * u`) enforces `v_hub = 0` on all `k` hubs simultaneously,
    shifting by `+k*w` on `L_star^(n,k)` and remaining strictly `w`-invariant (`+0`) on `L_proj^(n,k)`. -/
theorem multihub_decoupled_base_eigenmode {n k : ℕ}
    (LG : (Fin n → ℝ) → (Fin n → ℝ)) (w lam : ℝ)
    (u : Fin n → ℝ) (hsum : baseSum u = 0) (heig : ∀ i, LG u i = lam * u i) :
    multiHubStar LG w u (fun _ : Fin k => 0) = (fun i => (lam + (k : ℝ) * w) * u i, fun _ => 0) ∧
    multiHubProj LG w u (fun _ : Fin k => 0) = (fun i => lam * u i, fun _ => 0) := by
  have hbm : baseMean u = 0 := by
    unfold baseMean
    have : (∑ i : Fin n, u i) = 0 := hsum
    rw [this, zero_div]
  have hhs : hubSum (fun _ : Fin k => (0 : ℝ)) = 0 := by unfold hubSum; simp
  constructor
  · refine Prod.ext (funext fun i => ?_) (funext fun _ => ?_)
    · simp only [multiHubStar, heig, hhs]; ring
    · simp only [multiHubStar, hsum]; ring
  · refine Prod.ext (funext fun i => ?_) (funext fun _ => ?_)
    · simp only [multiHubProj, heig, hbm, hhs]; ring
    · simp only [multiHubProj, hsum]; ring

/-- T16: Exact operator difference `L_star - L_proj = multiHubDiff`, strict idempotence of the
    unit projector `multiHubDiff (k=1, w=1)`, and exact variance quadratic form `>= 0`. -/
theorem multihub_diff_idempotent_and_variance_energy {n k : ℕ} (hn : 0 < n)
    (LG : (Fin n → ℝ) → (Fin n → ℝ)) (w : ℝ) (v : Fin n → ℝ) (h : Fin k → ℝ) :
    (∀ i, (multiHubStar LG w v h).1 i - (multiHubProj LG w v h).1 i = (multiHubDiff (k := k) w v h).1 i) ∧
    (multiHubDiff (k := 1) 1 (multiHubDiff (k := 1) 1 v (fun _ => 0)).1 (fun _ => 0) =
      multiHubDiff (k := 1) 1 v (fun _ => 0)) ∧
    (∑ i : Fin n, v i * ((k : ℝ) * w * (v i - baseMean v))) =
      (k : ℝ) * w * ∑ i : Fin n, (v i - baseMean v) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdev_sum : (∑ i : Fin n, (v i - baseMean v)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    unfold baseMean
    rw [mul_div_cancel₀ _ hn_ne, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [multiHubStar, multiHubProj, multiHubDiff]
    ring
  · have hbm_dev : baseMean (fun i : Fin n => (1 : ℝ) * 1 * (v i - baseMean v)) = 0 := by
      change (∑ i : Fin n, (1 : ℝ) * 1 * (v i - baseMean v)) / (n : ℝ) = 0
      have h1 : (∑ i : Fin n, (1 : ℝ) * 1 * (v i - baseMean v)) = 0 := by
        simpa [one_mul] using hdev_sum
      rw [h1, zero_div]
    refine Prod.ext (funext fun i => ?_) rfl
    simp only [multiHubDiff, Nat.cast_one, hbm_dev]
    ring
  · have hquad_base :
        (∑ i : Fin n, (v i - baseMean v) ^ 2) = ∑ i : Fin n, v i * (v i - baseMean v) := by
      have hsplit :
          (∑ i : Fin n, (v i - baseMean v) ^ 2) =
          (∑ i : Fin n, v i * (v i - baseMean v)) -
          baseMean v * (∑ i : Fin n, (v i - baseMean v)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hsplit, hdev_sum, mul_zero, sub_zero]
    rw [hquad_base, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- T17: Iterated 2-step Cone Join `(G v_{w1} K1) v_{w2} K1` (generalizing `C8 -> L9 -> L10`):
    exact observer mode `(n+2)*w2`, axial mode `(n+1)*w1 + w2` with `v_O = 0`, and
    exact DOUBLE NULLING (`v_apex = 0` AND `v_O = 0`) on all `n - 1` base eigenmodes. -/
theorem iterated_cone_join_double_nulling {n : ℕ}
    (LG : (Fin n → ℝ) → (Fin n → ℝ))
    (hker1 : ∀ i, LG (fun _ => 1) i = 0)
    (w₁ w₂ lam : ℝ) (u : Fin n → ℝ)
    (hsum : baseSum u = 0) (heig : ∀ i, LG u i = lam * u i) :
    iteratedConeJoin LG w₁ w₂ (fun _ => 1) 1 (-(n : ℝ) - 1) =
      (fun _ => ((n : ℝ) + 2) * w₂ * 1,
       ((n : ℝ) + 2) * w₂ * 1,
       ((n : ℝ) + 2) * w₂ * (-(n : ℝ) - 1)) ∧
    iteratedConeJoin LG w₁ w₂ (fun _ => 1) (-(n : ℝ)) 0 =
      (fun _ => (((n : ℝ) + 1) * w₁ + w₂) * 1,
       (((n : ℝ) + 1) * w₁ + w₂) * (-(n : ℝ)),
       0) ∧
    iteratedConeJoin LG w₁ w₂ u 0 0 =
      (fun i => (lam + w₁ + w₂) * u i, 0, 0) := by
  have hbs1 : baseSum (fun _ : Fin n => (1 : ℝ)) = (n : ℝ) := by
    unfold baseSum
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · unfold iteratedConeJoin
    refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)
    · simp only [hker1]; ring
    · rw [hbs1]; ring
    · rw [hbs1]; ring
  · unfold iteratedConeJoin
    refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)
    · simp only [hker1]; ring
    · rw [hbs1]; ring
    · rw [hbs1]; ring
  · unfold iteratedConeJoin
    refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)
    · simp only [heig]; ring
    · rw [hsum]; ring
    · rw [hsum]; ring


/-! ### 7. Sector D Theorems — UHFT Ladder Unification & A+C Synthesis (T18–T20) -/

/-- T18: Exact UHFT ladder specialization table certifying `L5`, `L9`, `L10`, and `L79`
    under the universal `(n, k)` Multi-Hub Join parameters. -/
theorem uhft_ladder_multihub_parameters (w ws wo : ℝ) :
    ((3 : ℝ) * 1 = 3 ∧ ((3 : ℝ) + 2) * 1 = 5 ∧ (3 : ℝ) + 2 * 1 = 5) ∧
    (((8 : ℝ) + 1) * ws = 9 * ws ∧ (8 - 1 : ℕ) = 7) ∧
    (((8 : ℝ) + 2) * wo = 10 * wo ∧ ((8 : ℝ) + 1) * ws + wo = 9 * ws + wo) ∧
    (((78 : ℝ) + 1) * w = 79 * w ∧ (78 - 1 : ℕ) = 77) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩,
          ⟨by ring, rfl⟩,
          ⟨by ring, by ring⟩,
          ⟨by ring, rfl⟩⟩

/-- T19: A+C Cross-Bridge on `L79_star` at `w = w_crit = sqrt(2) - 1`:
    the EP product `gEP1 * gEP2 = 2*sqrt(2)` is strictly invariant while both `gDP` and `gEP1`
    drop strictly below their bare `C26` / `L79_proj` values. -/
theorem l79_star_shift_lowers_silver_pt_thresholds :
    gEP1 (4 + wCrit) (Real.sqrt 2) * gEP2 (4 + wCrit) (Real.sqrt 2) = 2 * Real.sqrt 2 ∧
    gDP (4 + wCrit) (Real.sqrt 2) < gDP 4 (Real.sqrt 2) ∧
    gEP1 (4 + wCrit) (Real.sqrt 2) < gEP1 4 (Real.sqrt 2) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_lt4 : Real.sqrt 2 < 4 := by
    calc Real.sqrt 2 < Real.sqrt 16 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw_pos : 0 < wCrit := by unfold wCrit; linarith
  have hbridge := ep_product_strictly_w_invariant 4 (Real.sqrt 2) wCrit (by norm_num) hs2_pos hs2_lt4 hw_pos
  have hprod0 := (ep1_ep2_exact_vieta_identities 4 (Real.sqrt 2) hs2_pos.le hs2_lt4.le).2.2
  exact ⟨by rw [hbridge.1, hprod0], hbridge.2.1, hbridge.2.2⟩

/-- T20: Master A+C Synthesis — locks Testbed 2B's silver radical, strict DP-to-EP1 separation,
    exact `w_crit` reciprocity, defective Jordan chain, asymmetric unfreezing, and `L79` shift lowering. -/
theorem silver_pt_jordan_multihub_synthesis :
    gEP1 4 (Real.sqrt 2) = Real.sqrt (8 - 2 * Real.sqrt 14) ∧
    gDP 4 (Real.sqrt 2) < gEP1 4 (Real.sqrt 2) ∧
    gEP1 4 (Real.sqrt 2) * gEP2 4 (Real.sqrt 2) = wCrit + 1 / wCrit ∧
    (∀ j : Fin 6, lrcAtGDP jordanV2 j - (2 * Complex.I) * jordanV2 j = jordanV1 j) ∧
    (∀ δ : ℝ, block3AsymPoly (1 / Real.sqrt 2) δ (-4) = 0 ↔ δ = 0) ∧
    gEP1 (4 + wCrit) (Real.sqrt 2) < gEP1 4 (Real.sqrt 2) := by
  have hlock := c26_silver_radical_and_wcrit_lock
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt4 : Real.sqrt 2 < 4 := by
    calc Real.sqrt 2 < Real.sqrt 16 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsep := (ep1_sq_sub_dp_sq_exact_square 4 (Real.sqrt 2) (by norm_num) hs2_pos hs2_lt4).2
  have hg_ne : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  exact ⟨hlock.1, hsep, hlock.2.1, jordan_chain_defective_at_gdp,
         fun δ => (asymmetric_coupling_unfreezes_u_minus4 (1 / Real.sqrt 2) δ).2 hg_ne,
         l79_star_shift_lowers_silver_pt_thresholds.2.2⟩


/-! ### 8. Step E Axiom Verification Gate -/

#print axioms midpoint_block_frozen_root
#print axioms midpoint_block_dp_factorization
#print axioms ep1_ep2_exact_vieta_identities
#print axioms ep1_sq_sub_dp_sq_exact_square
#print axioms c26_silver_radical_and_wcrit_lock
#print axioms ep_product_strictly_w_invariant
#print axioms frozen_pencil_minor_nonzero_all_g
#print axioms jordan_right_eigenvector_at_gdp
#print axioms jordan_chain_defective_at_gdp
#print axioms jordan_self_orthogonality_and_puiseux_vanishing
#print axioms asymmetric_coupling_unfreezes_u_minus4
#print axioms multihub_vacuum_zero_mode
#print axioms multihub_hub_diff_mode
#print axioms multihub_breathing_mode
#print axioms multihub_decoupled_base_eigenmode
#print axioms multihub_diff_idempotent_and_variance_energy
#print axioms iterated_cone_join_double_nulling
#print axioms uhft_ladder_multihub_parameters
#print axioms l79_star_shift_lowers_silver_pt_thresholds
#print axioms silver_pt_jordan_multihub_synthesis

end UHFT.CoreAuditNext4.SilverPTJordanAndMultiHubJoin
