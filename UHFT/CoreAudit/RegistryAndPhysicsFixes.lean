import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace UHFT.CoreAudit

/-- Analytic slow-roll spectral index for pole-plateau potential V(φ) = V₀(1 − (μ/φ)^p)². -/
noncomputable def polePlateauNs (p Ne : ℝ) : ℝ :=
  1 - 2 * (p + 1) / ((p + 2) * Ne)

/-- Corrects Cosmic Atlas: at p = 3, N_e = 60, n_s = 1 − 8/(5 N_e) = 146/150 ≈ 0.97333,
    strictly below the erroneously printed p = 2 formula 1 − 3/(2 N_e) = 0.975 by 1/600. -/
theorem pole_plateau_p3_vs_p2 :
    polePlateauNs 3 60 = 146 / 150 ∧
    polePlateauNs 2 60 = 1 - 3 / (2 * 60) ∧
    polePlateauNs 2 60 - polePlateauNs 3 60 = 1 / 600 := by
  unfold polePlateauNs
  norm_num

/-- Formal refutation of broken Cosmic Atlas Adelic rung N = 16:
    ℓ_* · α_scale¹⁶ > 0.4 cm, exceeding the claimed proton radius 0.8412 fm by > 12 OOM. -/
theorem adelic_rung16_refutes_proton_radius :
    (6.0365e-31 : ℝ) * (74.4866 : ℝ) ^ 16 > (4 / 10 : ℝ) := by
  norm_num

/-- Formal refutation of broken Cosmic Atlas Adelic rung N = 78:
    ℓ_* · α_scale⁷⁸ > 10¹⁰⁰ cm, exceeding 81.6 Gly (≈ 7.72e28 cm) by > 70 OOM. -/
theorem adelic_rung78_refutes_81Gly :
    (6.0365e-31 : ℝ) * (74.4866 : ℝ) ^ 78 > (10 : ℝ) ^ 100 := by
  have h1 : (10 : ℝ) ^ 11 < (74 : ℝ) ^ 6 := by norm_num
  have h2 : (74 : ℝ) ^ 6 ≤ (74.4866 : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) (by norm_num) 6
  have h6 : (10 : ℝ) ^ 11 < (74.4866 : ℝ) ^ 6 := lt_of_lt_of_le h1 h2
  have h78 : ((10 : ℝ) ^ 11) ^ 13 < ((74.4866 : ℝ) ^ 6) ^ 13 :=
    pow_lt_pow_left₀ h6 (by positivity) (by norm_num)
  have h_eq1 : ((10 : ℝ) ^ 11) ^ 13 = (10 : ℝ) ^ 143 := by norm_num
  have h_eq2 : ((74.4866 : ℝ) ^ 6) ^ 13 = (74.4866 : ℝ) ^ 78 := by
    rw [← pow_mul]
  rw [h_eq1, h_eq2] at h78
  have h_fin : (10 : ℝ) ^ 100 < (6.0365e-31 : ℝ) * (10 : ℝ) ^ 143 := by norm_num
  nlinarith

/-- Certifies that the Z₃ twin-top formula m_twin = ε⁷ M_* lands cleanly in (2567, 2571) GeV
    across ε ∈ [0.013424, 0.013425] and M_* = 3.269 × 10¹⁶ GeV. -/
theorem twin_top_mass_bracket {ε : ℝ}
    (hlo : (0.013424 : ℝ) ≤ ε) (hhi : ε ≤ (0.013425 : ℝ)) :
    (2567 : ℝ) < ε ^ 7 * (3.269e16 : ℝ) ∧ ε ^ 7 * (3.269e16 : ℝ) < (2571 : ℝ) := by
  have hpow_lo : (0.013424 : ℝ) ^ 7 ≤ ε ^ 7 := pow_le_pow_left₀ (by norm_num) hlo 7
  have hpow_hi : ε ^ 7 ≤ (0.013425 : ℝ) ^ 7 := pow_le_pow_left₀ (by linarith) hhi 7
  constructor <;> nlinarith

/-- Exact Bombieri–Weil legacy solver bug certificate:
    flipping −c₀‖h‖² to +c₀‖h‖² shifts every quadratic form value upward by +2 c₀‖h‖². -/
theorem bombieri_weil_sign_flip_shift (E_int c0 normSq : ℝ) :
    (E_int + c0 * normSq) - (E_int - c0 * normSq) = 2 * c0 * normSq := by
  ring

theorem bombieri_weil_c0_shift_magnitude :
    2 * (5.3722 : ℝ) = 10.7444 := by
  norm_num

/-- Exact Archimedean confining wall potential Φ_wall(d) = artanh(e^{−d/2}) + arctan(e^{−d/2}). -/
noncomputable def phiWall (d : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + Real.exp (-d / 2)) / (1 - Real.exp (-d / 2))) +
  Real.arctan (Real.exp (-d / 2))

noncomputable def Vwall (L u : ℝ) : ℝ :=
  phiWall (L / 2 - u) + phiWall (L / 2 + u)

/-- Strict positivity of Φ_wall(d) for all interior distances d > 0. -/
theorem phiWall_pos {d : ℝ} (hd : 0 < d) : 0 < phiWall d := by
  unfold phiWall
  set x := Real.exp (-d / 2)
  have hx_pos : 0 < x := Real.exp_pos _
  have hx_lt1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - x := by linarith
  have hgt1 : 1 < (1 + x) / (1 - x) := (one_lt_div hden).mpr (by linarith)
  have hlog : 0 < Real.log ((1 + x) / (1 - x)) := Real.log_pos hgt1
  have harctan : 0 < Real.arctan x := by
    simpa [Real.arctan_zero] using Real.arctan_strictMono hx_pos
  linarith

/-- Even symmetry and strict interior positivity of V_wall(u) on (−L/2, L/2). -/
theorem Vwall_even (L u : ℝ) : Vwall L (-u) = Vwall L u := by
  unfold Vwall
  rw [add_comm]
  congr 1 <;> ring_nf

theorem Vwall_pos {L u : ℝ} (hu1 : -L / 2 < u) (hu2 : u < L / 2) :
    0 < Vwall L u := by
  unfold Vwall
  exact add_pos (phiWall_pos (by linarith)) (phiWall_pos (by linarith))

/-- Dark-energy scale sensitivity certificate: replacing M_Pl⁴ by M_*⁴ = (ε M_Pl)⁴
    suppresses any unprotected GUT instanton density by ε⁴ < 4 × 10⁻⁸ (> 7 OOM). -/
theorem dark_energy_uv_scale_suppression {ε MPl ρ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 0.013425) (hM : 0 < MPl) (hρ : 0 < ρ) :
    (ε * MPl) ^ 4 * ρ < (4e-8 : ℝ) * (MPl ^ 4 * ρ) := by
  have hpow : ε ^ 4 ≤ (0.013425 : ℝ) ^ 4 := pow_le_pow_left₀ hε0 hε1 4
  have hlt : (0.013425 : ℝ) ^ 4 < (4e-8 : ℝ) := by norm_num
  have hscale : 0 < MPl ^ 4 * ρ := by positivity
  have heq : (ε * MPl) ^ 4 * ρ = ε ^ 4 * (MPl ^ 4 * ρ) := by ring
  rw [heq]
  exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hpow hlt) hscale

#print axioms pole_plateau_p3_vs_p2
#print axioms adelic_rung16_refutes_proton_radius
#print axioms adelic_rung78_refutes_81Gly
#print axioms twin_top_mass_bracket
#print axioms phiWall_pos
#print axioms dark_energy_uv_scale_suppression

end UHFT.CoreAudit
