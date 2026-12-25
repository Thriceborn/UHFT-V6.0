import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace UHFT.Horizons

/-- Woodard real-time kernel mode growth factor exp(t² / (4T²)). -/
noncomputable def woodardKernelMode (T t : ℝ) : ℝ :=
  Real.exp (t ^ 2 / (4 * T ^ 2))

/-- Band-limited discrete-EFT frequency horizon predicate: |ω| ≤ M_*. -/
def inDiscreteEFTHorizon (M_star ω : ℝ) : Prop := |ω| ≤ M_star

/-- 1. Discrete-EFT frequency truncation: if ω is in the horizon |ω| ≤ M_*
       and 0 < M_* < Ω_UV, then |ω| < Ω_UV (blocking the |Re(Ω)| → ∞ kernel limit). -/
theorem discrete_eft_blocks_infinite_omega {M_star ω Ω_UV : ℝ}
    (_hM : 0 < M_star) (hband : inDiscreteEFTHorizon M_star ω) (hUV : M_star < Ω_UV) :
    |ω| < Ω_UV := by
  unfold inDiscreteEFTHorizon at hband
  linarith

/-- 2. Bounded C26(D3h) elliptic passband ceiling: 0 ≤ ν ≤ 4 + √2 < 6. -/
theorem c26_elliptic_spectrum_upper_bound {ν : ℝ}
    (h0 : 0 ≤ ν) (hmax : ν ≤ 4 + Real.sqrt 2) :
    0 ≤ ν ∧ ν < 6 := by
  have hs2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨h0, by linarith⟩

/-- 3. Non-collapse of Woodard kernel on unrestricted real-time spaces:
       for any T > 0 and rate C > 0, there exists t > 0 where exp(t² / (4T²)) > exp(C t). -/
theorem woodard_kernel_unbounded_for_large_t {T C : ℝ} (hT : 0 < T) (hC : 0 < C) :
    ∃ t : ℝ, 0 < t ∧ Real.exp (C * t) < woodardKernelMode T t := by
  refine ⟨4 * C * T ^ 2 + 1, by positivity, ?_⟩
  unfold woodardKernelMode
  apply Real.exp_lt_exp.mpr
  have hT2 : 0 < 4 * T ^ 2 := by positivity
  rw [lt_div_iff₀ hT2]
  nlinarith

/-- 4. Biological metric-coupling suppression wall:
       If 0 ≤ F and F / M_*² < 10⁻³², then (F / M_*²)² < 10⁻⁶⁴. -/
theorem horizon_biological_metric_suppression {F M_star : ℝ}
    (hF : 0 ≤ F) (_hM : 0 < M_star) (hbound : F / M_star ^ 2 < (1e-32 : ℝ)) :
    (F / M_star ^ 2) ^ 2 < (1e-64 : ℝ) := by
  have h0 : 0 ≤ F / M_star ^ 2 := by positivity
  nlinarith

#print axioms discrete_eft_blocks_infinite_omega
#print axioms c26_elliptic_spectrum_upper_bound
#print axioms woodard_kernel_unbounded_for_large_t
#print axioms horizon_biological_metric_suppression

end UHFT.Horizons
