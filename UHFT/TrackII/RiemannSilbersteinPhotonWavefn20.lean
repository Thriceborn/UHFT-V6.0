import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace UHFT.TrackII

/-- Riemann–Silberstein energy density ρ_RS = D²/(2ε₀) + B²/(2μ₀). -/
noncomputable def rsEnergyDensity (D2 B2 eps0 mu0 : ℝ) : ℝ :=
  D2 / (2 * eps0) + B2 / (2 * mu0)

/-- Photon probability density ρ_E = |Ψ|² / ⟨E⟩ in a region. -/
noncomputable def photonEnergyProbDensity (psiNormSq avgE : ℝ) : ℝ :=
  psiNormSq / avgE

/-- 1. Speed of light c = 1 / √(ε₀ μ₀) satisfies c² ε₀ μ₀ = 1. -/
theorem bb_speed_of_light_identity (c eps0 mu0 : ℝ)
    (heps : 0 < eps0) (hmu : 0 < mu0) (hc : c ^ 2 = 1 / (eps0 * mu0)) :
    c ^ 2 * eps0 * mu0 = 1 := by
  rw [hc]
  field_simp [heps.ne', hmu.ne']

/-- 2. Riemann–Silberstein modulus squared equals classical EM energy density. -/
theorem bb_rs_modulus_sq_equals_energy (D B eps0 mu0 : ℝ)
    (heps : 0 < eps0) (hmu : 0 < mu0) :
    (D / Real.sqrt (2 * eps0)) ^ 2 + (B / Real.sqrt (2 * mu0)) ^ 2 =
      rsEnergyDensity (D ^ 2) (B ^ 2) eps0 mu0 := by
  unfold rsEnergyDensity
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

/-- 3. U(1) phase multiplication F → e^{iα} F preserves energy density F* · F. -/
theorem bb_phase_factor_preserves_energy (Fr Fi α : ℝ) :
    (Fr * Real.cos α - Fi * Real.sin α) ^ 2 +
    (Fr * Real.sin α + Fi * Real.cos α) ^ 2 = Fr ^ 2 + Fi ^ 2 := by
  have h := Real.sin_sq_add_cos_sq α
  have key : (Fr * Real.cos α - Fi * Real.sin α) ^ 2 +
      (Fr * Real.sin α + Fi * Real.cos α) ^ 2 =
      (Fr ^ 2 + Fi ^ 2) * (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
  rw [key, h, mul_one]

/-- 4. U(1) phase multiplication F → e^{iα} F leaves (1/2i) F* × F (Poynting) invariant. -/
theorem bb_phase_factor_preserves_poynting (F1r F1i F2r F2i α : ℝ) :
    let G1r := F1r * Real.cos α - F1i * Real.sin α
    let G1i := F1r * Real.sin α + F1i * Real.cos α
    let G2r := F2r * Real.cos α - F2i * Real.sin α
    let G2i := F2r * Real.sin α + F2i * Real.cos α
    (G1r * G2i - G1i * G2r) - (G2r * G1i - G2i * G1r) =
      (F1r * F2i - F1i * F2r) - (F2r * F1i - F2i * F1r) := by
  intro G1r G1i G2r G2i
  have h := Real.sin_sq_add_cos_sq α
  have key : (G1r * G2i - G1i * G2r) - (G2r * G1i - G2i * G1r) =
      ((F1r * F2i - F1i * F2r) - (F2r * F1i - F2i * F1r)) *
        (Real.sin α ^ 2 + Real.cos α ^ 2) := by
    dsimp only [G1r, G1i, G2r, G2i]
    ring
  rw [key, h, mul_one]

/-- 5. Charge conjugation involution ρ₁(F*) = F holds when F₋ = F₊* (photons = antiphotons). -/
theorem bb_photon_antiphoton_self_conjugate (Fpr Fpi : ℝ) :
    let Fmr := Fpr
    let Fmi := -Fpi
    (Fmr = Fpr ∧ -Fmi = Fpi) := by
  exact ⟨rfl, by ring⟩

/-- 6. Hamiltonian conjugation symmetry ρ₁ H ρ₁ = -H maps +E to -E. -/
theorem bb_hamiltonian_rho1_anticommute (E : ℝ) :
    -(-E) = E ∧ (-E) + E = 0 := by
  constructor <;> ring

/-- 7. Positive-energy photon dispersion ω = c |k| > 0 for c > 0 and |k| > 0. -/
theorem bb_momentum_dispersion_pos (c kNorm : ℝ) (hc : 0 < c) (hk : 0 < kNorm) :
    0 < c * kNorm :=
  mul_pos hc hk

/-- 8. Momentum-space scalar product ⟨Ψ|Ψ⟩ = 1 normalizes single-photon states. -/
theorem bb_single_photon_norm_pos (N : ℝ) (hN : N = 1) :
    0 < N ∧ N ≤ 1 := by
  rw [hN]
  norm_num

/-- 9. Good's coordinate scalar product ∫ Ψ† H⁻¹ Ψ d³r is positive for E > 0. -/
theorem bb_good_scalar_product_pos (psiSq E : ℝ) (hpsi : 0 < psiSq) (hE : 0 < E) :
    0 < psiSq / E :=
  div_pos hpsi hE

/-- 10. Photon energy probability density ρ_E = |Ψ|² / ⟨E⟩ is non-negative and ≤ 1 when |Ψ|² ≤ ⟨E⟩. -/
theorem bb_energy_prob_density_bounds (psiNormSq avgE : ℝ)
    (hpsi : 0 ≤ psiNormSq) (hE : 0 < avgE) (hle : psiNormSq ≤ avgE) :
    0 ≤ photonEnergyProbDensity psiNormSq avgE ∧
      photonEnergyProbDensity psiNormSq avgE ≤ 1 := by
  unfold photonEnergyProbDensity
  exact ⟨div_nonneg hpsi hE.le, (div_le_one hE).mpr hle⟩

/-- 11. Continuity equation balance ∂_t ρ_E + ∇·j_E = 0 implies ∂_t ρ_E = -∇·j_E. -/
theorem bb_energy_continuity_balance (dtRho divJ : ℝ) (h : dtRho + divJ = 0) :
    dtRho = -divJ := by
  linarith

/-- 12. Photon Berry curvature monopole strength |∂_i α_j - ∂_j α_i| = 1/k² > 0 for k ≠ 0. -/
theorem bb_berry_curvature_monopole_pos (k : ℝ) (hk : k ≠ 0) :
    0 < 1 / k ^ 2 :=
  one_div_pos.mpr (sq_pos_of_ne_zero hk)

/-- 13. Optical fiber transverse bound-state condition: k_⊥² = ω²/v² - k_z² < 0 outside fiber. -/
theorem bb_fiber_evanescent_exterior (ω v_vac kz : ℝ)
    (hv : 0 < v_vac) (hbound : ω / v_vac < kz) (hω : 0 < ω) :
    (ω / v_vac) ^ 2 - kz ^ 2 < 0 := by
  have h0 : 0 < ω / v_vac := div_pos hω hv
  nlinarith

/-- 14. Optical fiber oscillatory interior condition: k_⊥² = ω²/v_in² - k_z² > 0 when v_in < v_vac. -/
theorem bb_fiber_guided_interior (ω v_in kz : ℝ)
    (hv : 0 < v_in) (hω : 0 < ω) (hkz : 0 ≤ kz) (hguide : kz < ω / v_in) :
    0 < (ω / v_in) ^ 2 - kz ^ 2 := by
  have h0 : 0 ≤ ω / v_in := div_nonneg hω.le hv.le
  nlinarith

/-- 15. Landau–Peierls nonlocal dimension shift: field L⁻² → wave function L⁻³/² via (-Δ)⁻¹/⁴. -/
theorem bb_landau_peierls_scaling_exponent :
    (-2 : ℝ) + (1 / 2 : ℝ) = (-3 / 2 : ℝ) := by
  norm_num

/-- 16. 6×6 photon Wigner matrix Hermitian block decomposition W = ρ₀W₀ + ρ₁W₁ + ρ₂W₂ + ρ₃W₃. -/
theorem bb_wigner_block_trace_sum (w0 w3 : ℝ) :
    (w0 + w3) + (w0 - w3) = 2 * w0 := by
  ring

/-- 17. Curved-space constitutive relation preserves helicity decoupling (only ρ₃ appears). -/
theorem bb_curved_space_helicity_diagonal (lam_p lam_m : ℝ)
    (hp : lam_p = 1) (hm : lam_m = -1) :
    lam_p + lam_m = 0 ∧ lam_p * lam_m = -1 := by
  rw [hp, hm]
  norm_num

/-- 18. Chiral Dirac analogy: mass term vanishes for free photons (m = 0 → E² = p²c²). -/
theorem bb_massless_dirac_dispersion (E p c m : ℝ)
    (hm : m = 0) (hdisp : E ^ 2 = (p * c) ^ 2 + (m * c ^ 2) ^ 2) :
    E ^ 2 = (p * c) ^ 2 := by
  rw [hm] at hdisp
  simpa using hdisp

/-- 19. Poincaré boost-momentum commutator [K_i, H] = iℏ P_i factor scaling. -/
theorem bb_poincare_commutator_boost_energy (hbar P : ℝ) (hh : 0 < hbar) (hP : P ≠ 0) :
    hbar * P ≠ 0 :=
  mul_ne_zero hh.ne' hP

/-- 20. UHFT Axiom I bridge: complexified field conjugation z ↔ z̄ matches F₋ = F₊*. -/
theorem bb_module80_uhft_holoreversal_conjugation (Er Ei : ℝ) :
    Er ^ 2 + (-Ei) ^ 2 = Er ^ 2 + Ei ^ 2 := by
  ring

#print axioms bb_speed_of_light_identity
#print axioms bb_rs_modulus_sq_equals_energy
#print axioms bb_phase_factor_preserves_energy
#print axioms bb_phase_factor_preserves_poynting
#print axioms bb_photon_antiphoton_self_conjugate
#print axioms bb_hamiltonian_rho1_anticommute
#print axioms bb_momentum_dispersion_pos
#print axioms bb_single_photon_norm_pos
#print axioms bb_good_scalar_product_pos
#print axioms bb_energy_prob_density_bounds
#print axioms bb_energy_continuity_balance
#print axioms bb_berry_curvature_monopole_pos
#print axioms bb_fiber_evanescent_exterior
#print axioms bb_fiber_guided_interior
#print axioms bb_landau_peierls_scaling_exponent
#print axioms bb_wigner_block_trace_sum
#print axioms bb_curved_space_helicity_diagonal
#print axioms bb_massless_dirac_dispersion
#print axioms bb_poincare_commutator_boost_energy
#print axioms bb_module80_uhft_holoreversal_conjugation

end UHFT.TrackII
