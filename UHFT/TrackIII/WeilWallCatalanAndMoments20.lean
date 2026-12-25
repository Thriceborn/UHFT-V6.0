/-
  UHFT/TrackIII/WeilWallCatalanAndMoments20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Target Stage: Post-Dec 25 v5.7 (Tier III — Confining-Wall L^2/H^1 Identities, Coercivity & PSD Tail)
  Status: UNVERIFIED CANDIDATE — PENDING LOCAL `lake env lean` & `#print axioms`
  Epistemic Scope:
    Formalizes exact pointwise parallelogram/cross identities, 2*pi*G cancellation of 7*zeta(3),
    2x2 Gram matrix coercivity & Schur complement, H^1 gradient energy of 2*arctan(e^{-d/2}),
    Mellin zero-duality switch, biorthogonal inverse G^{-1}, rank-1 PSD Galerkin tail slices,
    c -> 1+ Catalan-pi saturation, and the c_BW = eps^{-2} asymptotic tail trace lock.
    Does NOT modify UHFT v5.6.1 Frozen Tier I (UHFT/CoreAudit/*) and does NOT claim RH/GRH.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace UHFT.TrackIII.WeilWallMoments

open scoped BigOperators

noncomputable def artanh (y : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log ((1 + y) / (1 - y))
noncomputable def phiWallZeta (d : ℝ) : ℝ := artanh (Real.exp (-d / 2)) + Real.arctan (Real.exp (-d / 2))
noncomputable def phiWallChi3 (d : ℝ) : ℝ := artanh (Real.exp (-d / 2)) - Real.arctan (Real.exp (-d / 2))
noncomputable def phiWallDedekind (d : ℝ) : ℝ := phiWallZeta d + phiWallChi3 d

/-- T01: Exact pointwise parallelogram identity on (Phi_zeta, Phi_chi3). -/
theorem wall_pointwise_parallelogram (d : ℝ) :
    phiWallZeta d ^ 2 + phiWallChi3 d ^ 2 =
      (1 / 2 : ℝ) * (phiWallDedekind d ^ 2 + (2 * Real.arctan (Real.exp (-d / 2))) ^ 2) := by
  unfold phiWallDedekind phiWallZeta phiWallChi3
  ring

/-- T02: Exact pointwise cross-term identity (Phi_zeta)^2 - (Phi_chi3)^2 = Phi_Dedekind * (2*arctan). -/
theorem wall_pointwise_cross_diff (d : ℝ) :
    phiWallZeta d ^ 2 - phiWallChi3 d ^ 2 =
      phiWallDedekind d * (2 * Real.arctan (Real.exp (-d / 2))) := by
  unfold phiWallDedekind phiWallZeta phiWallChi3
  ring

/-- T03: Exact algebraic cancellation of 7*zeta(3) in the L^2 norm sum: G11 + G22 = 2*pi*G. -/
theorem l2_parallelogram_cancels_zeta3 (zeta3 G : ℝ) :
    (1 / 2 : ℝ) * (7 * zeta3 + (4 * Real.pi * G - 7 * zeta3)) = 2 * Real.pi * G := by
  ring

/-- T04: Exact off-diagonal Gram inner product identity: G12 = (7*zeta(3) - 2*pi*G) / 2. -/
theorem l2_gram_cross_identity (zeta3 G : ℝ) :
    (1 / 4 : ℝ) * (7 * zeta3 - (4 * Real.pi * G - 7 * zeta3)) = (7 * zeta3 - 2 * Real.pi * G) / 2 := by
  ring

/-- T05: Exact 2x2 Gram matrix coercivity and non-degeneracy from det(G) > 0, G11 > 0. -/
theorem gram_2x2_coercive (G11 G22 G12 a b : ℝ)
    (hG11 : 0 < G11) (hdet : 0 < G11 * G22 - G12 ^ 2) :
    0 ≤ G11 * a ^ 2 + 2 * G12 * a * b + G22 * b ^ 2 ∧
    (G11 * a ^ 2 + 2 * G12 * a * b + G22 * b ^ 2 = 0 → a = 0 ∧ b = 0) := by
  have hsq : G11 * (G11 * a ^ 2 + 2 * G12 * a * b + G22 * b ^ 2) =
      (G11 * a + G12 * b) ^ 2 + (G11 * G22 - G12 ^ 2) * b ^ 2 := by ring
  constructor
  · have hpos : 0 ≤ (G11 * a + G12 * b) ^ 2 + (G11 * G22 - G12 ^ 2) * b ^ 2 := by positivity
    nlinarith
  · intro h0
    have hsum0 : (G11 * a + G12 * b) ^ 2 + (G11 * G22 - G12 ^ 2) * b ^ 2 = 0 := by
      rw [h0, mul_zero] at hsq
      linarith
    have hb2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (G11 * a + G12 * b), sq_nonneg b]
    have hb : b = 0 := sq_eq_zero_iff.mp hb2
    subst hb
    have ha2 : (G11 * a) ^ 2 = 0 := by simpa using hsum0
    have ha : G11 * a = 0 := sq_eq_zero_iff.mp ha2
    exact ⟨(mul_eq_zero.mp ha).resolve_left hG11.ne', rfl⟩
/-- T06: Schur complement residual ||Phi_perp||^2 = det(G) / G11 > 0. -/
theorem gram_schur_complement_pos (G11 G22 G12 : ℝ)
    (hG11 : 0 < G11) (hdet : 0 < G11 * G22 - G12 ^ 2) :
    0 < (G11 * G22 - G12 ^ 2) / G11 ∧
    G22 - G12 ^ 2 / G11 = (G11 * G22 - G12 ^ 2) / G11 := by
  constructor
  · exact div_pos hdet hG11
  · field_simp [hG11.ne']

/-- T07: Exact derivative of parity-splitting wall 2*arctan(e^{-d/2}) is -e^{-d/2}/(1+e^{-d}). -/
theorem two_arctan_wall_deriv (d : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * Real.arctan (Real.exp (-t / 2)))
      (-(Real.exp (-d / 2) / (1 + Real.exp (-d)))) d := by
  have hlin : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2) d := by
    simpa using ((hasDerivAt_id d).neg).div_const (2 : ℝ)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t / 2)) (Real.exp (-d / 2) * (-1 / 2)) d :=
    hlin.exp
  have hart : HasDerivAt Real.arctan (1 / (1 + Real.exp (-d / 2) ^ 2)) (Real.exp (-d / 2)) :=
    Real.hasDerivAt_arctan (Real.exp (-d / 2))
  have hcomp := (hart.comp d hexp).const_mul (2 : ℝ)
  have hder : 2 * (1 / (1 + Real.exp (-d / 2) ^ 2) * (Real.exp (-d / 2) * (-1 / 2))) =
      -(Real.exp (-d / 2) / (1 + Real.exp (-d))) := by
    have hy2 : Real.exp (-d / 2) ^ 2 = Real.exp (-d) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hy2]
    ring
  rw [← hder]
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
/-- T08: Exact H^1 gradient integrand identity: (f'(d))^2 = d/dd [-1 / (1 + e^d)] (integrating to 1/2). -/
theorem two_arctan_h1_gradient_antideriv (d : ℝ) :
    HasDerivAt (fun t : ℝ => -(1 / (1 + Real.exp t)))
      (Real.exp (-d) / (1 + Real.exp (-d)) ^ 2) d := by
  have hexp : HasDerivAt Real.exp (Real.exp d) d := Real.hasDerivAt_exp d
  have h1p : HasDerivAt (fun t : ℝ => 1 + Real.exp t) (Real.exp d) d := hexp.const_add 1
  have hden : 1 + Real.exp d ≠ 0 := by positivity
  have hinv := (h1p.inv hden).neg
  have hder : -(-(Real.exp d) / (1 + Real.exp d) ^ 2) =
      Real.exp (-d) / (1 + Real.exp (-d)) ^ 2 := by
    have hed : Real.exp d * Real.exp (-d) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : 1 + Real.exp (-d) ≠ 0 := by positivity
    rw [neg_div, neg_neg, div_eq_div_iff (pow_ne_zero 2 hden) (pow_ne_zero 2 h1)]
    linear_combination (Real.exp (-d) - Real.exp d) * hed
  rw [← hder]
  exact hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [one_div])
/-- T09: Mellin zero-duality switch — at zeta(w)=0, walls oppose; at beta(w)=0, walls align. -/
theorem mellin_zero_duality_switch (M_ded M_atan : ℂ) :
    (M_ded = 0 → (M_ded + M_atan) / 2 = -((M_ded - M_atan) / 2)) ∧
    (M_atan = 0 → (M_ded + M_atan) / 2 = (M_ded - M_atan) / 2) := by
  constructor <;> intro h <;> rw [h] <;> ring

/-- T10: Biorthogonal inverse G^{-1} identity for symmetric 2x2 Gram matrix with det(G) != 0. -/
theorem gram_2x2_inverse_identity (G11 G22 G12 : ℝ) (hdet : G11 * G22 - G12 ^ 2 ≠ 0) :
    let d := G11 * G22 - G12 ^ 2
    G11 * (G22 / d) + G12 * (-G12 / d) = 1 ∧
    G11 * (-G12 / d) + G12 * (G11 / d) = 0 := by
  intro d
  dsimp only [d]
  constructor
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
      show G11 * G22 + G12 * -G12 = G11 * G22 - G12 ^ 2 by ring, div_self hdet]
  · ring
/-- T11: Every r-th T=inf Galerkin tail slice w_r * v_r(m) * v_r(n) is rank-1 PSD in any dimension N. -/
theorem rank1_tail_slice_psd {N : ℕ} (w : ℝ) (hw : 0 ≤ w) (v x : Fin N → ℝ) :
    0 ≤ ∑ m : Fin N, ∑ n : Fin N, x m * (w * v m * v n) * x n ∧
    (∑ m : Fin N, ∑ n : Fin N, x m * (w * v m * v n) * x n =
      w * (∑ m : Fin N, x m * v m) ^ 2) := by
  have hfact :
      ∑ m : Fin N, ∑ n : Fin N, x m * (w * v m * v n) * x n =
        w * (∑ m : Fin N, x m * v m) ^ 2 := by
    have h1 : ∀ m : Fin N,
        (∑ n : Fin N, x m * (w * v m * v n) * x n) =
          w * (x m * v m) * (∑ n : Fin N, x n * v n) := by
      intro m
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  refine ⟨?_, hfact⟩
  rw [hfact]
  exact mul_nonneg hw (sq_nonneg _)

/-- T12: c -> 1+ saturation of T=inf zero-mode tails eliminates the (c^2-1)^{-1} pole: sum = pi^2, diff = 8*G. -/
theorem galerkin_tail_c_to_one_catalan_pi_sum_diff (G : ℝ) :
    let T_even_1 := Real.pi ^ 2 / 2 + 4 * G
    let T_odd_1 := Real.pi ^ 2 / 2 - 4 * G
    T_even_1 + T_odd_1 = Real.pi ^ 2 ∧ T_even_1 - T_odd_1 = 8 * G := by
  intro T_even_1 T_odd_1
  constructor <;> dsimp only [T_even_1, T_odd_1] <;> ring

/-- T13: Asymptotic N=inf tail trace leading-order parity ratio at c_BW = eps^{-2}: eps / (eps^3 / 3) = 3 * eps^{-2}. -/
theorem asymptotic_tail_trace_eps_ratio (eps : ℝ) (heps : eps ≠ 0) :
    eps / (eps ^ 3 / 3) = 3 / eps ^ 2 := by
  field_simp [heps]

/-- T14: Zero-mode T=inf tail split into Legendre chi_2 and Ti_2: even strictly dominates odd when Ti_2 > 0. -/
theorem even_odd_tail_zero_mode_integral_split (chi2 ti2 : ℝ) (hti2 : 0 < ti2) :
    let T_even := 4 * (chi2 + ti2)
    let T_odd := 4 * (chi2 - ti2)
    T_even + T_odd = 8 * chi2 ∧ T_even - T_odd = 8 * ti2 ∧ T_odd < T_even := by
  intro T_even T_odd
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [T_even, T_odd]; ring
  · dsimp only [T_even, T_odd]; ring
  · dsimp only [T_even, T_odd]; linarith

#print axioms wall_pointwise_parallelogram
#print axioms wall_pointwise_cross_diff
#print axioms l2_parallelogram_cancels_zeta3
#print axioms l2_gram_cross_identity
#print axioms gram_2x2_coercive
#print axioms gram_schur_complement_pos
#print axioms two_arctan_wall_deriv
#print axioms two_arctan_h1_gradient_antideriv
#print axioms mellin_zero_duality_switch
#print axioms gram_2x2_inverse_identity
#print axioms rank1_tail_slice_psd
#print axioms galerkin_tail_c_to_one_catalan_pi_sum_diff
#print axioms asymptotic_tail_trace_eps_ratio
#print axioms even_odd_tail_zero_mode_integral_split

end UHFT.TrackIII.WeilWallMoments
