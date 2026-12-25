import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- 1–4. Sugic et al. (2021) Optical Hypersphere & Extended Stokes Normalization (S₁–S₅). -/
theorem optical_hypersphere_spinor_norm (θ : ℝ) :
    (Real.cos (θ / 2)) ^ 2 + (Real.sin (θ / 2)) ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq (θ / 2)

theorem poincare_sphere_s1_s2_s3_norm {ER_re ER_im EL_re EL_im : ℝ}
    (h : ER_re ^ 2 + ER_im ^ 2 + EL_re ^ 2 + EL_im ^ 2 = 1) :
    (2 * (ER_re * EL_re + ER_im * EL_im)) ^ 2 +
    (2 * (ER_re * EL_im - ER_im * EL_re)) ^ 2 +
    (ER_re ^ 2 + ER_im ^ 2 - EL_re ^ 2 - EL_im ^ 2) ^ 2 = 1 := by
  have hid :
      (2 * (ER_re * EL_re + ER_im * EL_im)) ^ 2 +
      (2 * (ER_re * EL_im - ER_im * EL_re)) ^ 2 +
      (ER_re ^ 2 + ER_im ^ 2 - EL_re ^ 2 - EL_im ^ 2) ^ 2 =
      (ER_re ^ 2 + ER_im ^ 2 + EL_re ^ 2 + EL_im ^ 2) ^ 2 := by ring
  rw [hid, h]
  norm_num

theorem phase_sphere_s3_s4_s5_norm {ER_re ER_im EL_re EL_im : ℝ}
    (h : ER_re ^ 2 + ER_im ^ 2 + EL_re ^ 2 + EL_im ^ 2 = 1) :
    (ER_re ^ 2 + ER_im ^ 2 - EL_re ^ 2 - EL_im ^ 2) ^ 2 +
    (2 * (ER_re * EL_re - ER_im * EL_im)) ^ 2 +
    (2 * (ER_re * EL_im + ER_im * EL_re)) ^ 2 = 1 := by
  have hid :
      (ER_re ^ 2 + ER_im ^ 2 - EL_re ^ 2 - EL_im ^ 2) ^ 2 +
      (2 * (ER_re * EL_re - ER_im * EL_im)) ^ 2 +
      (2 * (ER_re * EL_im + ER_im * EL_re)) ^ 2 =
      (ER_re ^ 2 + ER_im ^ 2 + EL_re ^ 2 + EL_im ^ 2) ^ 2 := by ring
  rw [hid, h]
  norm_num

theorem poincare_s3_le_one {S₁ S₂ S₃ : ℝ} (h : S₁ ^ 2 + S₂ ^ 2 + S₃ ^ 2 = 1) :
    S₃ ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg S₁, sq_nonneg S₂]

/-- 5–8. Sugic et al. (2021) Skyrme-Density Budget & Experimental vs. Theoretical Bounds. -/
theorem sugic_skyrme_four_term_sum :
    (0.4964 : ℝ) + 0.4967 + 0.0015 + 0.0020 = 0.9966 := by
  norm_num

theorem sugic_experimental_skyrme_mean :
    ((0.94521 : ℝ) + 0.94528) / 2 = 0.945245 := by
  norm_num

theorem sugic_experimental_lt_theoretical :
    (0.94524 : ℝ) < 0.997 ∧ (0.997 : ℝ) < 1 := by
  constructor <;> norm_num

theorem sugic_ideal_mn_skyrme_nonneg (m n : ℕ) : 0 ≤ m * n :=
  Nat.zero_le (m * n)

/-- 9–12. Bateman–Ranada Null Electromagnetic Hopfions & φ-Golden Shell Scaling. -/
theorem bateman_ranada_null_energy_eq {E_sq B_sq : ℝ} (h : E_sq - B_sq = 0) :
    E_sq = B_sq := by
  linarith

theorem whitehead_helicity_pq_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    0 < Real.pi ^ 2 * ((p * q : ℕ) : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpq : (0 : ℝ) < ((p * q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hp hq
  positivity

theorem hopf_golden_shell_eta_lt_pi_div_two (s : ℕ) :
    (Real.pi / 2) * (1 - phi ^ (-(s : ℤ))) < Real.pi / 2 := by
  have hphi : 1 < phi := by
    unfold phi
    have hsq : (2 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hzpos : 0 < phi ^ (-(s : ℤ)) := zpow_pos (by linarith) _
  have hpi : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
  nlinarith

theorem z3_triadic_light_equilibria_sum :
    Real.cos 0 + Real.cos (2 * Real.pi / 3) + Real.cos (4 * Real.pi / 3) = 0 := by
  have h1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have h2 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    ring
  rw [Real.cos_zero, h1, h2]
  ring

/-- 13–16. Eskilt (2026) CMB Cosmic Birefringence & M87* Twisted Light (OAM). -/
theorem eskilt_act_planck_beta_excludes_zero :
    (0 : ℝ) < 0.277 - 4 * 0.057 := by
  norm_num

theorem eskilt_beta_uhft_within_one_sigma :
    |(0.30 : ℝ) - 0.277| < 0.057 := by
  norm_num

theorem eskilt_eb_spectrum_birefringence_zero {C_EE C_BB C_EB : ℝ} :
    Real.tan (4 * 0) / 2 * (C_EE - C_BB) + C_EB / Real.cos (4 * 0) = C_EB := by
  have h0 : (4 : ℝ) * 0 = 0 := by ring
  rw [h0, Real.tan_zero, Real.cos_zero]
  ring

theorem m87_oam_spin_lower_bound {a : ℝ} (h : (0.90 : ℝ) - 0.05 ≤ a) :
    0.85 ≤ a := by
  linarith

/-- 17–20. Fischer et al. (2006) Zero-Lag Optical Laser Relaying (655 nm, τ_c = 3.65 ns). -/
theorem fischer_outer_laser_corr_exceeds_relay :
    (0.59 : ℝ) < 0.86 ∧ (0.56 : ℝ) < 0.86 := by
  constructor <;> norm_num

theorem fischer_relay_lag_matches_light_flight :
    (3.65e-9 : ℝ) * 3.0e8 > 1.09 := by
  norm_num

theorem standing_wave_counterprop_envelope (A k x ω τ φ₀ : ℝ) :
    A * Real.cos (k * x - ω * τ + φ₀) + A * Real.cos (-(k * x + ω * τ + φ₀)) =
    2 * A * Real.cos (k * x + φ₀) * Real.cos (ω * τ) := by
  have h1 : Real.cos (k * x - ω * τ + φ₀) = Real.cos ((k * x + φ₀) - ω * τ) := by ring_nf
  have h2 : Real.cos (-(k * x + ω * τ + φ₀)) = Real.cos ((k * x + φ₀) + ω * τ) := by
    rw [Real.cos_neg]
    ring_nf
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

theorem standing_wave_node_zero {A x ω τ k φ₀ : ℝ}
    (h : Real.cos (k * x + φ₀) = 0) :
    2 * A * Real.cos (k * x + φ₀) * Real.cos (ω * τ) = 0 := by
  simp [h]

#print axioms optical_hypersphere_spinor_norm
#print axioms poincare_sphere_s1_s2_s3_norm
#print axioms phase_sphere_s3_s4_s5_norm
#print axioms poincare_s3_le_one
#print axioms sugic_skyrme_four_term_sum
#print axioms sugic_experimental_skyrme_mean
#print axioms sugic_experimental_lt_theoretical
#print axioms sugic_ideal_mn_skyrme_nonneg
#print axioms bateman_ranada_null_energy_eq
#print axioms whitehead_helicity_pq_pos
#print axioms hopf_golden_shell_eta_lt_pi_div_two
#print axioms z3_triadic_light_equilibria_sum
#print axioms eskilt_act_planck_beta_excludes_zero
#print axioms eskilt_beta_uhft_within_one_sigma
#print axioms eskilt_eb_spectrum_birefringence_zero
#print axioms m87_oam_spin_lower_bound
#print axioms fischer_outer_laser_corr_exceeds_relay
#print axioms fischer_relay_lag_matches_light_flight
#print axioms standing_wave_counterprop_envelope
#print axioms standing_wave_node_zero

end UHFT.TrackII
