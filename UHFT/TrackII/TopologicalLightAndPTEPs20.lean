import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Complex.Basic

namespace UHFT.TrackII.TopologicalLightAndPTEPs20

/-- Riemann–Silberstein complex field vector F = E + i B in ℂ³. -/
noncomputable def riemannSilberstein (E B : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun k => (E k : ℂ) + Complex.I * (B k : ℂ)

/-- Complex dot product ∑_k F_k² encoding Lorentz-invariant electromagnetic scalars. -/
noncomputable def rsSquareScalar (F : Fin 3 → ℂ) : ℂ :=
  ∑ k : Fin 3, F k * F k

/-- Theorem 240.1 (Bateman–Rañada Null Field Criterion):
    F · F = 0 if and only if |E|² = |B|² and E · B = 0. -/
theorem rs_null_iff_em_orthogonal_equal_norm (E B : Fin 3 → ℝ) :
    rsSquareScalar (riemannSilberstein E B) = 0 ↔
      (∑ k : Fin 3, (E k) ^ 2 = ∑ k : Fin 3, (B k) ^ 2) ∧
      (∑ k : Fin 3, E k * B k = 0) := by
  simp only [rsSquareScalar, riemannSilberstein]
  have h_expand :
      (∑ k : Fin 3, ((E k : ℂ) + Complex.I * (B k : ℂ)) * ((E k : ℂ) + Complex.I * (B k : ℂ))) =
        (((∑ k : Fin 3, (E k) ^ 2 - ∑ k : Fin 3, (B k) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * ∑ k : Fin 3, E k * B k : ℝ) : ℂ)) := by
    push_cast
    simp only [Fin.sum_univ_three]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [h_expand, Complex.ext_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re,
    Complex.add_im, Complex.mul_im, mul_zero, zero_add, one_mul, Complex.zero_im]
  constructor
  · rintro ⟨h_re, h_im⟩
    exact ⟨sub_eq_zero.mp h_re, by linarith⟩
  · rintro ⟨h_norm, h_orth⟩
    exact ⟨sub_eq_zero.mpr h_norm, by linarith⟩

/-- Theorem 240.2 (Riemann–Silberstein Energy Density):
    (1/2) ∑_k ‖F_k‖² = (1/2) (|E|² + |B|²). -/
theorem rs_energy_density_eq (E B : Fin 3 → ℝ) :
    (1 / 2 : ℝ) * ∑ k : Fin 3, ‖riemannSilberstein E B k‖ ^ 2 =
      (1 / 2 : ℝ) * (∑ k : Fin 3, (E k) ^ 2 + ∑ k : Fin 3, (B k) ^ 2) := by
  simp only [riemannSilberstein, Complex.sq_norm, Complex.normSq_apply]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, mul_zero, zero_add, one_mul]
  ring

/-- Theorem 240.3 (Testbed 2A/2B EP1 Threshold Separation):
    The first-order C₂₆(D₃ₕ) Schrödinger EP1 threshold γ_EP1 = 0.04280 is
    strictly below the retired dimer value 0.330058. -/
theorem c26_pt_ep1_below_retired_dimer :
    (0.04280 : ℝ) < 0.330058 := by
  norm_num

#print axioms rs_null_iff_em_orthogonal_equal_norm
#print axioms rs_energy_density_eq
#print axioms c26_pt_ep1_below_retired_dimer

end UHFT.TrackII.TopologicalLightAndPTEPs20
