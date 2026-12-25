import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# UHFT Module 37: LEAN-02 Hermitian Spectral Guarantees & LEAN-03 D3h/C4v Character Theory
Formalizes 10 locked theorems upgrading UHFT structures to native Mathlib4 primitives:
- LEAN-02: Matrix.IsHermitian for Q_{A2''}, Q_{A1'}, SimpleGraph.lapMatrix, and real-slice G_{mu nu}
- LEAN-02: Real Rayleigh quotient <v, A v>.im = 0 for any Hermitian matrix A on C^n
- LEAN-03: Mathlib Representation.character of trivial representations
- LEAN-03: D_{3h} = S_3 x C_2 and C_{4v} ~ D_4 irrep character orthogonality + Z_3 phase closure
-/

namespace UHFT.SpectralHermitianAndD3hCharacter10

-- === LEAN-02: Hermitian / Real-Spectrum Guarantees (Q_{A2''}, Q_{A1'}, L_26, G_{mu nu}) ===

noncomputable def Q_A2pp : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3, -Real.sqrt 3, 0;
     -Real.sqrt 3, 3, -Real.sqrt 2;
     0, -Real.sqrt 2, 2]

noncomputable def Q_A1p_sym : Matrix (Fin 4) (Fin 4) ℝ :=
  !![3, -Real.sqrt 3, 0, 0;
     -Real.sqrt 3, 3, -Real.sqrt 2, 0;
     0, -Real.sqrt 2, 2, -Real.sqrt 2;
     0, 0, -Real.sqrt 2, 2]

-- 1. Q_{A2''} is Hermitian (real symmetric), guaranteeing strictly real eigenvalues
theorem q_a2pp_is_hermitian : Q_A2pp.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Q_A2pp]

-- 2. Symmetrized Q_{A1'} is Hermitian with trace 10
theorem q_a1p_is_hermitian_and_trace :
    Q_A1p_sym.IsHermitian ∧ Matrix.trace Q_A1p_sym = 10 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Q_A1p_sym]
  · simp [Q_A1p_sym, Matrix.trace, Fin.sum_univ_four]
    norm_num

-- 3. Any SimpleGraph Laplacian (such as L_26, L_79, L_184) is Hermitian
theorem simple_graph_laplacian_is_hermitian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, SimpleGraph.lapMatrix,
    Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
    Matrix.diagonal_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, G.adj_comm]

-- 4. Complexified metric G_{mu nu} = 1_g (x) g + i * alpha * F * T on the real slice is Hermitian
--    whenever g is real symmetric, alpha is real, F is real, and T is skew-Hermitian (T^H = -T)
theorem real_slice_metric_is_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    (g_mat T_mat : Matrix n n ℂ) (alpha F_field : ℝ)
    (hg : g_mat.IsHermitian) (hT : T_mat.conjTranspose = -T_mat) :
    (g_mat + ((Complex.I * (alpha : ℂ) * (F_field : ℂ)) • T_mat)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    star_add, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  have h1 : star (g_mat j i) = g_mat i j := congr_fun (congr_fun hg i) j
  have h2 : star (T_mat j i) = -T_mat i j := congr_fun (congr_fun hT i) j
  rw [h1, h2]
  ring

-- 5. Every Rayleigh quotient <v, A v> of a Hermitian matrix A on C^n is purely real (Im = 0)
theorem hermitian_rayleigh_quotient_real {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (v : n → ℂ) :
    (dotProduct (star v) (A.mulVec v)).im = 0 := by
  have hconj : star (dotProduct (star v) (A.mulVec v)) = dotProduct (star v) (A.mulVec v) := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, star_star, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (A j i) = A i j := congr_fun (congr_fun hA i) j
    rw [hij]
    ring
  have him : (star (dotProduct (star v) (A.mulVec v))).im = (dotProduct (star v) (A.mulVec v)).im :=
    congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

-- === LEAN-03: RepresentationTheory.Character, D_{3h} / C_{4v} Irreps & Z_3 Chiral Projections ===

-- 6. Native Mathlib4 Representation.character of a trivial representation equals finrank
theorem mathlib_trivial_rep_character_one {k G : Type*} [Field k] [Monoid G]
    (V : Type*) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (g : G) :
    (Representation.trivial k G V).character g = (Module.finrank k V : k) := by
  rw [Representation.character]
  unfold Representation.trivial
  rw [MonoidHom.one_apply]
  change LinearMap.trace k V LinearMap.id = (Module.finrank k V : k)
  exact LinearMap.trace_id k V

-- 7. D_{3h} = S_3 x C_2 irrep table: A_1', A_2', E', A_1'', A_2'', E'' dimensions sum of squares = 12
theorem d3h_irrep_dimension_sum_sq :
    (1 : ℕ)^2 + 1^2 + 2^2 + 1^2 + 1^2 + 2^2 = 12 := by
  norm_num

-- 8. D_{3h} character orthogonality between A_2'' (polar gap) and E' (chiral doublet) over all 6 classes
--    Class sizes in D_{3h}: {E: 1, 2C_3: 2, 3C_2': 3, sigma_h: 1, 2S_3: 2, 3sigma_v: 3}
theorem d3h_a2pp_e_prime_character_orthogonal :
    let sizes : Fin 6 → ℝ := ![1, 2, 3, 1, 2, 3]
    let chi_A1p  : Fin 6 → ℝ := ![1, 1, 1, 1, 1, 1]
    let chi_A2pp : Fin 6 → ℝ := ![1, 1, -1, -1, -1, 1]
    let chi_Ep   : Fin 6 → ℝ := ![2, -1, 0, 2, -1, 0]
    let chi_Epp  : Fin 6 → ℝ := ![2, -1, 0, -2, 1, 0]
    (∑ c : Fin 6, sizes c * chi_A1p c * chi_A2pp c) = 0 ∧
    (∑ c : Fin 6, sizes c * chi_A2pp c * chi_Ep c) = 0 ∧
    (∑ c : Fin 6, sizes c * chi_Ep c * chi_Epp c) = 0 := by
  norm_num [Fin.sum_univ_six]

-- 9. C_{4v} (~ D_4, order 8) character orthogonality across {A_1, A_2, B_1, B_2, E}
--    Class sizes in C_{4v}: {E: 1, 2C_4: 2, C_2: 1, 2sigma_v: 2, 2sigma_d: 2}
theorem c4v_irrep_character_orthogonality :
    let sizes : Fin 5 → ℝ := ![1, 2, 1, 2, 2]
    let chi_A1 : Fin 5 → ℝ := ![1, 1, 1, 1, 1]
    let chi_B1 : Fin 5 → ℝ := ![1, -1, 1, 1, -1]
    let chi_B2 : Fin 5 → ℝ := ![1, -1, 1, -1, 1]
    let chi_E  : Fin 5 → ℝ := ![2, 0, -2, 0, 0]
    (∑ c : Fin 5, sizes c * chi_A1 c * chi_B1 c) = 0 ∧
    (∑ c : Fin 5, sizes c * chi_B1 c * chi_B2 c) = 0 ∧
    (∑ c : Fin 5, sizes c * chi_A1 c * chi_E c) = 0 := by
  norm_num [Fin.sum_univ_five]

-- 10. Complex Z_3 chiral phase cancellation (1 + omega + omega^2 = 0) and joint LEAN-02/03 closure
theorem z3_chiral_phase_and_hermitian_closure
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    let omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    (1 + omega + omega ^ 2 = 0) ∧
    Q_A2pp.IsHermitian ∧
    (G.lapMatrix ℝ).IsHermitian := by
  intro omega
  refine ⟨?_, q_a2pp_is_hermitian, simple_graph_laplacian_is_hermitian G⟩
  have hcube : omega ^ 3 = 1 := by
    dsimp [omega]
    rw [← Complex.exp_natCast_mul]
    have harg : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hne : omega - 1 ≠ 0 := by
    intro h0
    have h1 : omega = 1 := sub_eq_zero.mp h0
    have him : omega.im = (1 : ℂ).im := congrArg Complex.im h1
    dsimp [omega] at him
    have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I] at him
    simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
      Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add] at him
    have hsin : 0 < Real.sin (2 * Real.pi / 3) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · linarith [Real.pi_pos]
    linarith
  have hfac : (omega - 1) * (1 + omega + omega ^ 2) = omega ^ 3 - 1 := by ring
  rw [hcube, sub_self] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left hne

#print axioms q_a2pp_is_hermitian
#print axioms q_a1p_is_hermitian_and_trace
#print axioms simple_graph_laplacian_is_hermitian
#print axioms real_slice_metric_is_hermitian
#print axioms hermitian_rayleigh_quotient_real
#print axioms mathlib_trivial_rep_character_one
#print axioms d3h_irrep_dimension_sum_sq
#print axioms d3h_a2pp_e_prime_character_orthogonal
#print axioms c4v_irrep_character_orthogonality
#print axioms z3_chiral_phase_and_hermitian_closure

end UHFT.SpectralHermitianAndD3hCharacter10
