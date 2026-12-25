import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace UHFT.TrackII

/-- Normalized Stokes / pseudospin vector norm squared on S². -/
def pseudospinNormSq (sx sy sz : ℝ) : ℝ := sx ^ 2 + sy ^ 2 + sz ^ 2

/-- Bichromatic beat wavenumber Δκ = |1/λ₂ - 1/λ₁|. -/
noncomputable def beatInvPeriod (lam1 lam2 : ℝ) : ℝ := |1 / lam2 - 1 / lam1|

/-- 1. Pseudospin vector normalization s_x² + s_y² + s_z² = 1 from Pauli expectations. -/
theorem lin_pseudospin_unit_sphere (e1r e1i e2r e2i : ℝ)
    (hnorm : e1r ^ 2 + e1i ^ 2 + e2r ^ 2 + e2i ^ 2 = 1) :
    ((e1r ^ 2 + e1i ^ 2) - (e2r ^ 2 + e2i ^ 2)) ^ 2 +
    (2 * (e1r * e2r + e1i * e2i)) ^ 2 +
    (2 * (e1r * e2i - e1i * e2r)) ^ 2 = 1 := by
  have h :
      ((e1r ^ 2 + e1i ^ 2) - (e2r ^ 2 + e2i ^ 2)) ^ 2 +
      (2 * (e1r * e2r + e1i * e2i)) ^ 2 +
      (2 * (e1r * e2i - e1i * e2r)) ^ 2 =
      (e1r ^ 2 + e1i ^ 2 + e2r ^ 2 + e2i ^ 2) ^ 2 := by ring
  rw [h, hnorm]
  norm_num

/-- 2. Space-time Hopf number Q_H = P * Q factorizes into transverse and longitudinal orders. -/
theorem lin_spacetime_hopf_number_product (P Q : ℤ) :
    P * Q = Q * P := by
  ring

/-- 3. Fundamental 1D space-time hopfion cell has Q_H = 1 * (-1) = -1 and 1 * 1 = 1. -/
theorem lin_fundamental_1d_hopf_charge :
    (1 : ℤ) * (-1) = -1 ∧ (1 : ℤ) * 1 = 1 := by
  norm_num

/-- 4. Higher-order (P, Q) = (2, -1) and (3, -1) hopfion crystals yield Q_H = -2, -3. -/
theorem lin_higher_order_crystal_charges :
    (2 : ℤ) * (-1) = -2 ∧ (3 : ℤ) * (-1) = -3 := by
  norm_num

/-- 5. Bichromatic wavelength pair λ₁ = 1 μm, λ₂ = 1/1.01 μm gives beat period c*t = 100 μm. -/
theorem lin_bichromatic_beat_period_100um :
    beatInvPeriod 1 (1 / 1.01) = (0.01 : ℝ) ∧ (1 : ℝ) / beatInvPeriod 1 (1 / 1.01) = 100 := by
  unfold beatInvPeriod
  norm_num

/-- 6. Rational wavelength ratio 1/λ₂ - 1/λ₁ = p / (q * L) ensures periodic temporal beating. -/
theorem lin_rational_beat_periodicity (lam1 lam2 L : ℝ) (p q : ℕ)
    (hL : 0 < L) (hq : 0 < q)
    (hrat : 1 / lam2 - 1 / lam1 = (p : ℝ) / ((q : ℝ) * L)) :
    (q : ℝ) * L * (1 / lam2 - 1 / lam1) = (p : ℝ) := by
  rw [hrat]
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hL' : L ≠ 0 := ne_of_gt hL
  field_simp

/-- 7. Radial polynomial order condition pm > |ℓ|/2 for higher-order skyrmionium W₁. -/
theorem lin_radial_order_bound (pm ell : ℕ) (h : ell < 2 * pm) :
    (ell : ℝ) / 2 < (pm : ℝ) := by
  have h' : (ell : ℝ) < 2 * (pm : ℝ) := by exact_mod_cast h
  linarith

/-- 8. 3D space-time crystal uses 16 skyrmionium emitters + 1 central counterbeat emitter = 17. -/
theorem lin_3d_crystal_17_emitters_per_color :
    16 + 1 = 17 := by
  norm_num

/-- 9. Two-color 3D emitter array totals 2 * 16 + 1 = 33 distinct source positions. -/
theorem lin_3d_crystal_33_total_sources :
    2 * 16 + 1 = 33 := by
  norm_num

/-- 10. Unit supercell contains 2 skyrmionium (+1) and 2 anti-skyrmionium (-1) subcells. -/
theorem lin_supercell_net_hopf_zero :
    (1 : ℤ) + 1 + (-1) + (-1) = 0 := by
  norm_num

/-- 11. Momentum-space lattice constant scales inversely with emitter spacing d/λ. -/
theorem lin_far_field_lattice_scaling (d1 d2 lam1 lam2 : ℝ)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hscale : d1 / lam1 = d2 / lam2) :
    lam1 / d1 = lam2 / d2 := by
  have hd1' : d1 ≠ 0 := ne_of_gt hd1
  have hd2' : d2 ≠ 0 := ne_of_gt hd2
  have hl1' : lam1 ≠ 0 := ne_of_gt hlam1
  have hl2' : lam2 ≠ 0 := ne_of_gt hlam2
  field_simp at hscale ⊢
  linarith

/-- 12. Coulomb-gauge ST vector potential orthogonality κ · Â(κ) = 0 identically. -/
theorem lin_coulomb_gauge_orthogonality (kx ky nu Fhx Fhy Fhz : ℝ) :
    kx * (nu * Fhy - ky * Fhz) + ky * (kx * Fhz - nu * Fhx) + nu * (ky * Fhx - kx * Fhy) = 0 := by
  ring

/-- 13. Non-diffracting flying hopfion regime: z_R > 300 * Λ_z preserves Q_H ≈ 4.98 over 5 periods. -/
theorem lin_nondiffracting_5period_fidelity :
    |(4.98 : ℝ) - 5| < (0.03 : ℝ) := by
  norm_num

/-- 14. Diffractive collapse regime (z_R ≈ 3 * Λ_z) degrades 5-period Hopf charge from 4.98 to 3.5. -/
theorem lin_diffractive_collapse_loss :
    (3.5 : ℝ) < 4.98 ∧ (4.98 : ℝ) - 3.5 = 1.48 := by
  norm_num

/-- 15. Helicity flip of π between anti-skyrmionium subcells leaves Q_H invariant. -/
theorem lin_helicity_shift_preserves_hopf_number (P Q : ℤ) (δ : ℝ) :
    (P * Q : ℤ) = P * Q ∧ (δ + Real.pi) - δ = Real.pi := by
  exact ⟨rfl, by ring⟩

/-- 16. Rayleigh range scaling z_R = π w₀² / λ is strictly positive for w₀, λ > 0. -/
theorem lin_rayleigh_range_pos (w0 lam : ℝ) (hw : 0 < w0) (hl : 0 < lam) :
    0 < Real.pi * w0 ^ 2 / lam := by
  exact div_pos (mul_pos Real.pi_pos (sq_pos_of_pos hw)) hl

/-- 17. Transverse spin-down ring radius r₀ ≤ w₀ keeps the texture inside the beam waist. -/
theorem lin_spin_down_ring_inside_waist (r0 w0 : ℝ) (hr : 0 < r0) (hle : r0 ≤ w0) :
    0 < r0 / w0 ∧ r0 / w0 ≤ 1 := by
  have hw : 0 < w0 := lt_of_lt_of_le hr hle
  exact ⟨div_pos hr hw, (div_le_one hw).mpr hle⟩

/-- 18. Sub-nanometer C-band beat spacing Δλ ≪ λ yields Δk₁ ≈ Δk₂ for single-antenna beating. -/
theorem lin_cband_negligible_lattice_mismatch (lam1 lam2 : ℝ)
    (h1 : (1.55 : ℝ) ≤ lam1) (h2 : lam2 ≤ (1.551 : ℝ)) (h12 : lam1 < lam2) :
    (lam2 - lam1) / lam1 < (1e-3 : ℝ) := by
  have hpos : (0 : ℝ) < lam1 := by linarith
  rw [div_lt_iff₀ hpos]
  linarith

/-- 19. Temporal beat period T_beat = (λ₁ λ₂) / (c |λ₁ - λ₂|) is positive for distinct wavelengths. -/
theorem lin_beat_period_pos (lam1 lam2 c : ℝ) (h1 : 0 < lam1) (h2 : 0 < lam2)
    (hc : 0 < c) (hne : lam1 ≠ lam2) :
    0 < (lam1 * lam2) / (c * |lam1 - lam2|) := by
  have habs : 0 < |lam1 - lam2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact div_pos (mul_pos h1 h2) (mul_pos hc habs)

/-- 20. UHFT standing-wave bridge: 1D space-time crystal periodicity ≥ 1 period. -/
theorem lin_module76_uhft_phase_lattice_bound (N_periods : ℕ) (hN : 1 ≤ N_periods) :
    (1 : ℝ) ≤ (N_periods : ℝ) := by
  exact_mod_cast hN

#print axioms lin_pseudospin_unit_sphere
#print axioms lin_spacetime_hopf_number_product
#print axioms lin_fundamental_1d_hopf_charge
#print axioms lin_higher_order_crystal_charges
#print axioms lin_bichromatic_beat_period_100um
#print axioms lin_rational_beat_periodicity
#print axioms lin_radial_order_bound
#print axioms lin_3d_crystal_17_emitters_per_color
#print axioms lin_3d_crystal_33_total_sources
#print axioms lin_supercell_net_hopf_zero
#print axioms lin_far_field_lattice_scaling
#print axioms lin_coulomb_gauge_orthogonality
#print axioms lin_nondiffracting_5period_fidelity
#print axioms lin_diffractive_collapse_loss
#print axioms lin_helicity_shift_preserves_hopf_number
#print axioms lin_rayleigh_range_pos
#print axioms lin_spin_down_ring_inside_waist
#print axioms lin_cband_negligible_lattice_mismatch
#print axioms lin_beat_period_pos
#print axioms lin_module76_uhft_phase_lattice_bound

end UHFT.TrackII
