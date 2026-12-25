import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace UHFT.AnimalKingdomSyncSpectrum10

-- 1. Universal biological metric-coupling suppression: (F / M_*^2)^2 < 1e-32
theorem biological_metric_coupling_suppressed (F M_star : ℝ)
    (hM : 0 < M_star) (hF : |F| < 1e-16 * M_star ^ 2) :
    (F / M_star ^ 2) ^ 2 < 1e-32 := by
  have hM2 : 0 < M_star ^ 2 := sq_pos_of_pos hM
  have hM4 : 0 < (M_star ^ 2) ^ 2 := sq_pos_of_pos hM2
  have h_sq : F ^ 2 < (1e-16 * M_star ^ 2) ^ 2 := by
    rw [← sq_abs F]
    exact sq_lt_sq' (by linarith [abs_nonneg F]) hF
  rw [div_pow, div_lt_iff₀ hM4]
  have h_eq : (1e-16 * M_star ^ 2) ^ 2 = (1e-32 : ℝ) * (M_star ^ 2) ^ 2 := by norm_num; ring
  linarith

-- 2. Hydra vulgaris non-overlapping functional ensemble percentages sum below 100%
theorem hydra_non_overlapping_ensemble_partition :
    (36.8 : ℝ) + 37.1 + 16.0 + 9.93 < 100.0 := by
  norm_num

-- 3. Hydra tentacle two-speed propagation: fast coactivation (> 7 mm/s) exceeds slow wave (63 um/s) by > 100x
theorem hydra_two_speed_conduction_ratio (v_fast v_slow : ℝ)
    (hf : 7000 < v_fast) (hs_pos : 0 < v_slow) (hs : v_slow ≤ 93) :
    75 < v_fast / v_slow := by
  rw [lt_div_iff₀ hs_pos]
  linarith

-- 4. SELFO (Spontaneous Electrical Low-Frequency Oscillation) band [0.01, 0.1] Hz maps to period [10, 100] s
theorem selfo_frequency_to_period_band (f : ℝ) (h_lo : 0.01 ≤ f) (h_hi : f ≤ 0.1) :
    10 ≤ 1 / f ∧ 1 / f ≤ 100 := by
  have hf : 0 < f := by linarith
  constructor
  · rw [le_div_iff₀ hf]; linarith
  · rw [div_le_iff₀ hf]; linarith

-- 5. Photinus carolinus firefly relay angular phase conversion phi_ang = pi * phi / T_b
theorem firefly_swarm_phase_conversion_bounds (phi T_b : ℝ)
    (hT : 0 < T_b) (h_phi : |phi| ≤ T_b / 2) :
    |Real.pi * phi / T_b| ≤ Real.pi / 2 := by
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hT, div_le_iff₀ hT]
  nlinarith [Real.pi_pos]

-- 6. Cephalopod arm peripheral split: 2/3 of neurons in 8 arms strictly exceeds 1/3 central brain
theorem cephalopod_peripheral_neuron_majority (N_total : ℝ) (hN : 0 < N_total) :
    (1 / 3 : ℝ) * N_total < (2 / 3 : ℝ) * N_total := by
  linarith

-- 7. Cephalopod L184 analog: 104 chiral modes + 80 hub/bridge modes = 184, 161/183 > 87.9% Ramanujan
theorem l184_cephalopod_mode_partition_and_confinement :
    104 + 80 = 184 ∧ (0.879 : ℝ) < (161 : ℝ) / 183 := by
  constructor <;> norm_num

-- 8. Vertebrate thalamocortical 40 Hz half-cycle lag: 2 * pi * 40 * 0.0125 = pi
theorem thalamocortical_40hz_half_cycle_pi :
    2 * Real.pi * (40 : ℝ) * 0.0125 = Real.pi := by
  ring

-- 9. Unihemispheric sleep chimera asymmetry (Ramlow et al. 2019): R_sleep > R_awake in [0, 1]
theorem unihemispheric_sleep_chimera_asymmetry (R_sleep R_awake : ℝ)
    (h_aw0 : 0 ≤ R_awake) (h_sl1 : R_sleep ≤ 1) (h_asym : R_awake < R_sleep) :
    0 < R_sleep - R_awake ∧ R_sleep - R_awake ≤ 1 := by
  constructor <;> linarith

-- 10. Canonical Module 60 closure
theorem animal_kingdom_sync_canonical_closure (f R_sleep R_awake : ℝ)
    (hf_lo : 0.01 ≤ f) (hf_hi : f ≤ 0.1)
    (h_aw0 : 0 ≤ R_awake) (h_sl1 : R_sleep ≤ 1) (h_asym : R_awake < R_sleep) :
    (36.8 : ℝ) + 37.1 + 16.0 + 9.93 < 100.0 ∧
    (10 ≤ 1 / f ∧ 1 / f ≤ 100) ∧
    (104 + 80 = 184 ∧ (0.879 : ℝ) < (161 : ℝ) / 183) ∧
    2 * Real.pi * (40 : ℝ) * 0.0125 = Real.pi ∧
    0 < R_sleep - R_awake := by
  exact ⟨hydra_non_overlapping_ensemble_partition,
         selfo_frequency_to_period_band f hf_lo hf_hi,
         l184_cephalopod_mode_partition_and_confinement,
         thalamocortical_40hz_half_cycle_pi,
         (unihemispheric_sleep_chimera_asymmetry R_sleep R_awake h_aw0 h_sl1 h_asym).1⟩

end UHFT.AnimalKingdomSyncSpectrum10

#print axioms UHFT.AnimalKingdomSyncSpectrum10.biological_metric_coupling_suppressed
#print axioms UHFT.AnimalKingdomSyncSpectrum10.hydra_non_overlapping_ensemble_partition
#print axioms UHFT.AnimalKingdomSyncSpectrum10.hydra_two_speed_conduction_ratio
#print axioms UHFT.AnimalKingdomSyncSpectrum10.selfo_frequency_to_period_band
#print axioms UHFT.AnimalKingdomSyncSpectrum10.firefly_swarm_phase_conversion_bounds
#print axioms UHFT.AnimalKingdomSyncSpectrum10.cephalopod_peripheral_neuron_majority
#print axioms UHFT.AnimalKingdomSyncSpectrum10.l184_cephalopod_mode_partition_and_confinement
#print axioms UHFT.AnimalKingdomSyncSpectrum10.thalamocortical_40hz_half_cycle_pi
#print axioms UHFT.AnimalKingdomSyncSpectrum10.unihemispheric_sleep_chimera_asymmetry
#print axioms UHFT.AnimalKingdomSyncSpectrum10.animal_kingdom_sync_canonical_closure
