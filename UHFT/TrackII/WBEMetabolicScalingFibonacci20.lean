import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace UHFT.TrackII
noncomputable section

/-- Classic West–Brown–Enquist (WBE) Kleiber metabolic exponent B ∝ M^(3/4). -/
def wbeKleiberExponent : ℝ := 3 / 4

/-- Naive Euclidean surface-area-to-volume metabolic exponent 2/3. -/
def surfaceEuclideanExponent : ℝ := 2 / 3

/-- WBE radius scaling β = n^(-1/2) under area-preserving branching. -/
def wbeAreaPreservingRatio (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ))

/-- WBE length scaling γ = n^(-1/3) under space-filling 3D volume. -/
def wbeSpaceFillingLengthRatio (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 3 : ℝ))

/-- Allometric power law B(M) = B₀ M^b. -/
def kleiberB (B0 M b : ℝ) : ℝ := B0 * M ^ b

/-- Bounded sublinear scaling exponent family p / (p + 1) ∈ (0, 1). -/
def fibonacciMetabolicExponent (p : ℝ) : ℝ := p / (p + 1)

theorem kleiber_three_quarters_gt_two_thirds :
    surfaceEuclideanExponent < wbeKleiberExponent := by
  norm_num [surfaceEuclideanExponent, wbeKleiberExponent]

theorem kleiber_three_quarters_lt_one :
    wbeKleiberExponent < (1 : ℝ) := by
  norm_num [wbeKleiberExponent]

theorem wbe_area_preserving_bifurcation :
    2 * (wbeAreaPreservingRatio 2) ^ 2 = 1 := by
  unfold wbeAreaPreservingRatio
  simp only [Nat.cast_ofNat]
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem wbe_area_preserving_n_branches {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (wbeAreaPreservingRatio n) ^ 2 = 1 := by
  unfold wbeAreaPreservingRatio
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul (le_of_lt hn0)]
  norm_num
  rw [Real.rpow_neg_one, mul_inv_cancel₀ (ne_of_gt hn0)]

theorem wbe_space_filling_n_branches {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (wbeSpaceFillingLengthRatio n) ^ 3 = 1 := by
  unfold wbeSpaceFillingLengthRatio
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 3 : ℝ))) 3, ← Real.rpow_mul (le_of_lt hn0)]
  norm_num
  rw [Real.rpow_neg_one, mul_inv_cancel₀ (ne_of_gt hn0)]

theorem wbe_beta_sq_gamma_product_n2 :
    (2 : ℝ) * (wbeAreaPreservingRatio 2) ^ 2 * wbeSpaceFillingLengthRatio 2 =
    (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
  rw [wbe_area_preserving_bifurcation, one_mul]
  rfl

theorem kleiber_mass_specific_rate_decreases {B0 M1 M2 : ℝ}
    (hB : 0 < B0) (h1 : 0 < M1) (h12 : M1 < M2) :
    kleiberB B0 M2 wbeKleiberExponent / M2 < kleiberB B0 M1 wbeKleiberExponent / M1 := by
  unfold kleiberB wbeKleiberExponent
  have h2 : 0 < M2 := lt_trans h1 h12
  have heq1 : B0 * M1 ^ (3 / 4 : ℝ) / M1 = B0 * M1 ^ (-(1 / 4 : ℝ)) := by
    have hpow : M1 ^ (3 / 4 : ℝ) / M1 = M1 ^ (-(1 / 4 : ℝ)) := by
      rw [div_eq_iff (ne_of_gt h1), ← Real.rpow_add h1]
      norm_num [Real.rpow_one]
    rw [mul_div_assoc, hpow]
  have heq2 : B0 * M2 ^ (3 / 4 : ℝ) / M2 = B0 * M2 ^ (-(1 / 4 : ℝ)) := by
    have hpow : M2 ^ (3 / 4 : ℝ) / M2 = M2 ^ (-(1 / 4 : ℝ)) := by
      rw [div_eq_iff (ne_of_gt h2), ← Real.rpow_add h2]
      norm_num [Real.rpow_one]
    rw [mul_div_assoc, hpow]
  rw [heq1, heq2]
  apply mul_lt_mul_of_pos_left _ hB
  exact Real.rpow_lt_rpow_of_neg h1 h12 (by norm_num)

theorem kleiber_exponent_34_vs_23_for_large_mass {B0 M : ℝ} (hB : 0 < B0) (hM : 1 < M) :
    kleiberB B0 M surfaceEuclideanExponent < kleiberB B0 M wbeKleiberExponent := by
  unfold kleiberB surfaceEuclideanExponent wbeKleiberExponent
  apply mul_lt_mul_of_pos_left _ hB
  exact Real.rpow_lt_rpow_of_exponent_lt hM (by norm_num)

theorem kleiber_exponent_34_vs_23_for_small_mass {B0 M : ℝ} (hB : 0 < B0) (h0 : 0 < M) (hM : M < 1) :
    kleiberB B0 M wbeKleiberExponent < kleiberB B0 M surfaceEuclideanExponent := by
  unfold kleiberB surfaceEuclideanExponent wbeKleiberExponent
  apply mul_lt_mul_of_pos_left _ hB
  exact Real.rpow_lt_rpow_of_exponent_gt h0 hM (by norm_num)

theorem fibonacci_metabolic_p2_eq_two_thirds :
    fibonacciMetabolicExponent 2 = surfaceEuclideanExponent := by
  norm_num [fibonacciMetabolicExponent, surfaceEuclideanExponent]

theorem fibonacci_metabolic_p3_eq_three_quarters :
    fibonacciMetabolicExponent 3 = wbeKleiberExponent := by
  norm_num [fibonacciMetabolicExponent, wbeKleiberExponent]

theorem fibonacci_metabolic_in_unit_interval {p : ℝ} (hp : 0 < p) :
    0 < fibonacciMetabolicExponent p ∧ fibonacciMetabolicExponent p < 1 := by
  unfold fibonacciMetabolicExponent
  have hp1 : 0 < p + 1 := by linarith
  exact ⟨div_pos hp hp1, (div_lt_one hp1).mpr (by linarith)⟩

theorem fibonacci_metabolic_monotone {p1 p2 : ℝ} (h1 : 0 < p1) (h12 : p1 < p2) :
    fibonacciMetabolicExponent p1 < fibonacciMetabolicExponent p2 := by
  unfold fibonacciMetabolicExponent
  have hden1 : 0 < p1 + 1 := by linarith
  have hden2 : 0 < p2 + 1 := by linarith
  rw [div_lt_div_iff₀ hden1 hden2]
  nlinarith

theorem wbe_poiseuille_resistance_scales_r4 {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    0 < 8 * L / (Real.pi * r ^ 4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem wbe_hierarchical_generations_total_capillaries (n N : ℕ) :
    (n ^ N : ℝ) = (n : ℝ) ^ N := by
  push_cast; rfl

theorem wbe_lifespan_quarter_power {T0 M : ℝ} (hT : 0 < T0) (hM : 0 < M) :
    0 < T0 * M ^ (1 / 4 : ℝ) := by
  exact mul_pos hT (Real.rpow_pos_of_pos hM _)

theorem wbe_heart_rate_minus_quarter_power {f0 M1 M2 : ℝ} (hf : 0 < f0) (h1 : 0 < M1) (h12 : M1 < M2) :
    f0 * M2 ^ (-(1 / 4 : ℝ)) < f0 * M1 ^ (-(1 / 4 : ℝ)) := by
  apply mul_lt_mul_of_pos_left _ hf
  exact Real.rpow_lt_rpow_of_neg h1 h12 (by norm_num)

theorem wbe_lifetime_heartbeats_invariant (T0 f0 M : ℝ) (hM : 0 < M) :
    (T0 * M ^ (1 / 4 : ℝ)) * (f0 * M ^ (-(1 / 4 : ℝ))) = T0 * f0 := by
  calc (T0 * M ^ (1 / 4 : ℝ)) * (f0 * M ^ (-(1 / 4 : ℝ)))
      = (T0 * f0) * (M ^ (1 / 4 : ℝ) * M ^ (-(1 / 4 : ℝ))) := by ring
    _ = (T0 * f0) * M ^ ((1 / 4 : ℝ) + (-(1 / 4 : ℝ))) := by rw [← Real.rpow_add hM]
    _ = T0 * f0 := by norm_num

theorem kleiber_isometric_exponent_gap :
    (1 : ℝ) - wbeKleiberExponent = 1 / 4 := by
  norm_num [wbeKleiberExponent]

theorem kleiber_wbe_vs_surface_gap :
    wbeKleiberExponent - surfaceEuclideanExponent = 1 / 12 := by
  norm_num [wbeKleiberExponent, surfaceEuclideanExponent]

end
end UHFT.TrackII
