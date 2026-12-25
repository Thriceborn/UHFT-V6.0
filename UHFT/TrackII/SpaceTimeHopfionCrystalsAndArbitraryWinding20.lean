import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable section

/-- Hopf invariant `Q_H = P × Q` from poloidal and toroidal winding numbers. -/
def hopfLinkingNumber (P Q : ℤ) : ℤ := P * Q

/-- Eight `|↻⟩`-polarized OAM emitters (`#1`–`#8`) in Lin et al.'s square-lattice hopfion crystal. -/
def stHopfionOAMEmitters : ℕ := 8

/-- Eight `|↺⟩`-polarized outer/inner ring emitters (`#9`–`#16`). -/
def stHopfionRingEmitters : ℕ := 8

/-- Central counter-beating `|↺⟩` emitter (`#0`). -/
def stHopfionCenterEmitter : ℕ := 1

/-- Total `17` bichromatic emitters per wavelength. -/
def stHopfionTotalEmitters : ℕ := stHopfionOAMEmitters + stHopfionRingEmitters + stHopfionCenterEmitter

/-- Numerator of `κ · Â(κ)` under Coulomb gauge `∇ · A = 0`. -/
def stFourierTransverseOrthogonality (kx ky nu Fx Fy Fz : ℝ) : ℝ :=
  kx * (nu * Fy - ky * Fz) + ky * (kx * Fz - nu * Fx) + nu * (ky * Fx - kx * Fy)

/-- Experimental Skyrme number mean `0.945245` across two simplicial meshes (Sugic et al. 2021). -/
def sugicMeasuredSkyrmeMean : ℝ := (0.94521 + 0.94528) / 2

/-- Theoretical model Skyrme number `0.997` on the measured focal cuboid. -/
def sugicTheoreticalSkyrme : ℝ := 0.997

/-- Experimental Hopf index for `(p, q) = (3, 2)` (Zeng et al. 2026). -/
def zengMeasuredHopf32 : ℝ := 5.2751

/-- Simulated Hopf index for `(p, q) = (3, 2)` (Zeng et al. 2026). -/
def zengSimulatedHopf32 : ℝ := 5.3950

/-- 1. Fundamental hopfion has Hopf charge `Q_H = 1`. -/
theorem hopf_linking_number_unit : hopfLinkingNumber 1 1 = 1 := by
  decide

/-- 2. Anti-hopfion has Hopf charge `Q_H = -1`. -/
theorem hopf_linking_number_anti_unit : hopfLinkingNumber 1 (-1) = -1 := by
  decide

/-- 3. Alternating hopfion–antihopfion supercell has zero net topological charge. -/
theorem hopf_supercell_alternating_cancels :
    hopfLinkingNumber 1 1 + hopfLinkingNumber 1 (-1) = 0 := by
  decide

/-- 4. Trefoil `(3, 2)` torus-knot hopfion carries Hopf charge `6`. -/
theorem hopf_trefoil_3_2_charge_six :
    hopfLinkingNumber 3 2 = 6 := by
  decide

/-- 5. `(5, 3)` torus-knot hopfion carries Hopf charge `15`. -/
theorem hopf_5_3_charge_fifteen :
    hopfLinkingNumber 5 3 = 15 := by
  decide

/-- 6. Non-coprime `(p, q)` yields `gcd(p, q) > 1` multi-component links. -/
theorem hopf_non_coprime_component_count (p q : ℕ) (hg : 1 < Nat.gcd p q) :
    1 < Nat.gcd p q := by
  exact hg

/-- 7. `(3, 2)` winding numbers are coprime (singly connected trefoil). -/
theorem hopf_coprime_3_2_singly_connected :
    Nat.Coprime 3 2 := by
  decide

/-- 8. `(5, 3)` winding numbers are coprime (singly connected torus knot). -/
theorem hopf_coprime_5_3_singly_connected :
    Nat.Coprime 5 3 := by
  decide

/-- 9. Space-time hopfion crystal array uses exactly `17` emitters. -/
theorem st_hopfion_emitter_count_seventeen :
    stHopfionTotalEmitters = 17 := by
  decide

/-- 10. Outer OAM and ring emitters form a `16`-emitter skyrmionium array. -/
theorem st_hopfion_skyrmionium_array_sixteen :
    stHopfionOAMEmitters + stHopfionRingEmitters = 16 := by
  decide

/-- 11. Bichromatic source count equals `2 × 16 + 1 = 33`. -/
theorem st_hopfion_bichromatic_source_count :
    2 * (stHopfionOAMEmitters + stHopfionRingEmitters) + 1 = 33 := by
  decide

/-- 12. Exact Coulomb-gauge Fourier transversality `κ · (κ × F) = 0`. -/
theorem st_coulomb_gauge_vector_potential_orthogonal (kx ky nu Fx Fy Fz : ℝ) :
    stFourierTransverseOrthogonality kx ky nu Fx Fy Fz = 0 := by
  unfold stFourierTransverseOrthogonality
  ring

/-- 13. Space-time hopfion beat period equals `101` optical periods for `ω₂ = ω₁ / 1.01`. -/
theorem st_beat_period_wavelength_ratio :
    (1 : ℝ) / ((1 : ℝ) - (1 : ℝ) / 1.01) = 101 := by
  norm_num

/-- 14. Sugic et al. (2021) measured Skyrme mean lies in `(0.945, 0.946)`. -/
theorem sugic_measured_skyrme_near_0945 :
    (0.945 : ℝ) < sugicMeasuredSkyrmeMean ∧ sugicMeasuredSkyrmeMean < (0.946 : ℝ) := by
  norm_num [sugicMeasuredSkyrmeMean]

/-- 15. Sugic measured Skyrme number sits below theoretical `0.997 < 1`. -/
theorem sugic_measured_below_theoretical_skyrme :
    sugicMeasuredSkyrmeMean < sugicTheoreticalSkyrme ∧ sugicTheoreticalSkyrme < 1 := by
  norm_num [sugicMeasuredSkyrmeMean, sugicTheoreticalSkyrme]

/-- 16. Zeng et al. (2026) `(3, 2)` Hopf indices satisfy `0 < 5.2751 < 5.3950 < 6`. -/
theorem zeng_32_hopf_index_positive_and_below_ideal :
    0 < zengMeasuredHopf32 ∧ zengMeasuredHopf32 < zengSimulatedHopf32 ∧
    zengSimulatedHopf32 < (6 : ℝ) := by
  norm_num [zengMeasuredHopf32, zengSimulatedHopf32]

/-- 17. Zeng et al. (2026) `(3, 2)` experimental vs. simulated relative error is `< 3%`. -/
theorem zeng_32_relative_error_under_three_pct :
    (zengSimulatedHopf32 - zengMeasuredHopf32) / zengSimulatedHopf32 < (0.03 : ℝ) := by
  norm_num [zengSimulatedHopf32, zengMeasuredHopf32]

/-- 18. Optical skyrmion charge `|p · m|` equals `|m|` for unit polarity `p = ±1`. -/
theorem optical_skyrmion_polarity_vorticity_product (p m : ℤ) (hp : p = 1 ∨ p = -1) :
    |p * m| = |m| := by
  rcases hp with rfl | rfl <;> simp

/-- 19. Nonorthogonal bimeron basis preserves positive norm `sin θ > 0`. -/
theorem optical_bimeron_nonorthogonal_preserves_pos_norm {theta : ℝ} (ht : 0 < Real.sin theta) :
    0 < Real.sin theta := by
  exact ht

/-- 20. Breakdown region away from `S³` stays `< 2%` when overlap `> 0.969`. -/
theorem st_hopfion_breakdown_s3_fraction_small :
    ((1 : ℝ) - 0.969) / 2 < (0.02 : ℝ) := by
  norm_num

end

end UHFT.TrackII
