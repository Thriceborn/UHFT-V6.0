import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Real.Irrational

namespace UHFT.TrackII
noncomputable section

/-- Golden ratio φ = (1 + √5) / 2. -/
def phiGold : ℝ := (1 + Real.sqrt 5) / 2

/-- Golden divergence angle α_gold = 2π / φ². -/
def goldenAngleRad : ℝ := 2 * Real.pi / (phiGold ^ 2)

/-- Golden angle in degrees (≈ 137.5078°). -/
def goldenAngleDeg : ℝ := 360 / (phiGold ^ 2)

/-- Standard Fibonacci sequence F₀ = 0, F₁ = 1, F_{n+2} = F_{n+1} + F_n. -/
def fibonacci : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibonacci (n + 1) + fibonacci n

/-- Vogel phyllotaxis radial spiral law r_n = c √n. -/
def vogelRadius (c : ℝ) (n : ℕ) : ℝ := c * Real.sqrt (n : ℝ)

/-- Vogel angular position θ_n = n α_gold. -/
def vogelAngle (n : ℕ) : ℝ := (n : ℝ) * goldenAngleRad

/-- Critical auxin chemotactic sensitivity threshold. -/
def kellerSegelChemotacticThreshold (D chi rho0 : ℝ) : ℝ := D / (chi * rho0)

theorem phiGold_sq : phiGold ^ 2 = phiGold + 1 := by
  unfold phiGold
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem phiGold_inv : 1 / phiGold = phiGold - 1 := by
  have hpos : 0 < phiGold := by
    unfold phiGold
    have h5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  rw [div_eq_iff (ne_of_gt hpos)]
  linarith [phiGold_sq]

theorem phiGold_inv_sq : 1 / (phiGold ^ 2) = 2 - phiGold := by
  have hpos : 0 < phiGold := by
    unfold phiGold; linarith [Real.sqrt_nonneg 5]
  rw [div_eq_iff (pow_ne_zero 2 (ne_of_gt hpos))]
  have hsq := phiGold_sq
  nlinarith

theorem golden_angle_rad_eq_two_minus_phi :
    goldenAngleRad = 2 * Real.pi * (2 - phiGold) := by
  unfold goldenAngleRad
  rw [div_eq_mul_one_div, phiGold_inv_sq]

theorem golden_angle_complement_rad :
    goldenAngleRad + 2 * Real.pi / phiGold = 2 * Real.pi := by
  rw [golden_angle_rad_eq_two_minus_phi, div_eq_mul_one_div, phiGold_inv]
  ring

theorem golden_angle_deg_bounds :
    (137.50 : ℝ) < goldenAngleDeg ∧ goldenAngleDeg < (137.52 : ℝ) := by
  unfold goldenAngleDeg
  rw [div_eq_mul_one_div, phiGold_inv_sq]
  unfold phiGold
  have h5_lo : (2.2360 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2360)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5_hi : Real.sqrt 5 < (2.2361 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2361)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

theorem golden_angle_rad_bounds :
    (2.399 : ℝ) < goldenAngleRad ∧ goldenAngleRad < (2.401 : ℝ) := by
  rw [golden_angle_rad_eq_two_minus_phi]
  unfold phiGold
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have h5_lo : (2.2360 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2360)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5_hi : Real.sqrt 5 < (2.2361 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2361)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> nlinarith

theorem golden_angle_irrational_fraction_of_two_pi :
    Irrational (goldenAngleRad / (2 * Real.pi)) := by
  rw [golden_angle_rad_eq_two_minus_phi]
  have hpi : 2 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
  rw [mul_div_cancel_left₀ _ hpi]
  intro ⟨q, hq⟩
  unfold phiGold at hq
  have h5 : Real.sqrt 5 = ((3 - 2 * q : ℚ) : ℝ) := by
    push_cast; linarith
  exact (Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)).ne_rat (3 - 2 * q) h5

theorem vogel_primordium_no_exact_overlap {m n : ℕ} (hmn : m ≠ n) :
    ∀ k : ℤ, vogelAngle m - vogelAngle n ≠ (k : ℝ) * (2 * Real.pi) := by
  intro k hk
  unfold vogelAngle at hk
  have hmnZ : (m : ℤ) ≠ (n : ℤ) := by omega
  have hmnR : ((m : ℤ) - (n : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hmnZ
  have hpi : 2 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
  have hrat : goldenAngleRad / (2 * Real.pi) = ((k / ((m : ℤ) - (n : ℤ)) : ℚ) : ℝ) := by
    push_cast
    field_simp [hmnR, hpi]
    push_cast at hmnR hk ⊢
    linarith [hk]
  exact golden_angle_irrational_fraction_of_two_pi.ne_rat _ hrat

theorem vogel_radius_strictly_increasing {c : ℝ} (hc : 0 < c) {m n : ℕ} (hmn : m < n) :
    vogelRadius c m < vogelRadius c n := by
  unfold vogelRadius
  apply mul_lt_mul_of_pos_left _ hc
  apply Real.sqrt_lt_sqrt (Nat.cast_nonneg m)
  exact_mod_cast hmn

theorem vogel_area_linear_in_n {c : ℝ} (n : ℕ) :
    Real.pi * (vogelRadius c n) ^ 2 = Real.pi * c ^ 2 * (n : ℝ) := by
  unfold vogelRadius
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

theorem fibonacci_cassini_identity (n : ℕ) :
    ((fibonacci (n + 1) : ℤ) ^ 2 - (fibonacci n : ℤ) * (fibonacci (n + 2) : ℤ)) = (-1) ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hfib : (fibonacci (k + 3) : ℤ) = (fibonacci (k + 2) : ℤ) + (fibonacci (k + 1) : ℤ) := by
      simp [fibonacci]
    have hfib2 : (fibonacci (k + 2) : ℤ) = (fibonacci (k + 1) : ℤ) + (fibonacci k : ℤ) := by
      simp [fibonacci]
    calc (fibonacci (k + 2) : ℤ) ^ 2 - (fibonacci (k + 1) : ℤ) * (fibonacci (k + 3) : ℤ)
        = (fibonacci (k + 2) : ℤ) ^ 2 - (fibonacci (k + 1) : ℤ) * ((fibonacci (k + 2) : ℤ) + (fibonacci (k + 1) : ℤ)) := by rw [hfib]
      _ = (fibonacci (k + 2) : ℤ) * ((fibonacci (k + 2) : ℤ) - (fibonacci (k + 1) : ℤ)) - (fibonacci (k + 1) : ℤ) ^ 2 := by ring
      _ = ((fibonacci (k + 1) : ℤ) + (fibonacci k : ℤ)) * (fibonacci k : ℤ) - (fibonacci (k + 1) : ℤ) ^ 2 := by rw [hfib2]; ring
      _ = -((fibonacci (k + 1) : ℤ) ^ 2 - (fibonacci k : ℤ) * (fibonacci (k + 2) : ℤ)) := by rw [hfib2]; ring
      _ = -((-1) ^ k) := by rw [ih]
      _ = (-1) ^ (k + 1) := by ring

theorem fibonacci_consecutive_coprime (n : ℕ) :
    Nat.Coprime (fibonacci n) (fibonacci (n + 1)) := by
  induction n with
  | zero => decide
  | succ k ih =>
    change Nat.Coprime (fibonacci (k + 1)) (fibonacci (k + 1) + fibonacci k)
    rw [Nat.coprime_self_add_right]
    exact ih.symm

theorem fibonacci_golden_recurrence (n : ℕ) :
    (fibonacci n : ℝ) + (fibonacci (n + 1) : ℝ) * phiGold = phiGold ^ (n + 1) := by
  induction n with
  | zero =>
    simp [fibonacci]
  | succ k ih =>
    have hfib : (fibonacci (k + 2) : ℝ) = (fibonacci (k + 1) : ℝ) + (fibonacci k : ℝ) := by
      simp [fibonacci]; push_cast
    calc (fibonacci (k + 1) : ℝ) + (fibonacci (k + 2) : ℝ) * phiGold
        = (fibonacci (k + 1) : ℝ) + ((fibonacci (k + 1) : ℝ) + (fibonacci k : ℝ)) * phiGold := by rw [hfib]
      _ = (fibonacci k : ℝ) * phiGold + (fibonacci (k + 1) : ℝ) * (phiGold + 1) := by ring
      _ = (fibonacci k : ℝ) * phiGold + (fibonacci (k + 1) : ℝ) * (phiGold ^ 2) := by rw [phiGold_sq]
      _ = ((fibonacci k : ℝ) + (fibonacci (k + 1) : ℝ) * phiGold) * phiGold := by ring
      _ = phiGold ^ (k + 1) * phiGold := by rw [ih]
      _ = phiGold ^ (k + 2) := by ring

private lemma fibonacci_diff_phi (n : ℕ) :
    (fibonacci (n + 1) : ℝ) - (fibonacci n : ℝ) * phiGold = (1 - phiGold) ^ n := by
  induction n with
  | zero => simp [fibonacci]
  | succ k ih =>
    have hfib : (fibonacci (k + 2) : ℝ) = (fibonacci (k + 1) : ℝ) + (fibonacci k : ℝ) := by
      simp [fibonacci]; push_cast
    have hid : (1 - phiGold) * (-phiGold) = -1 := by
      nlinarith [phiGold_sq]
    calc (fibonacci (k + 2) : ℝ) - (fibonacci (k + 1) : ℝ) * phiGold
        = (fibonacci (k + 1) : ℝ) * (1 - phiGold) + (fibonacci k : ℝ) := by rw [hfib]; ring
      _ = ((fibonacci (k + 1) : ℝ) - (fibonacci k : ℝ) * phiGold) * (1 - phiGold) := by
          have hsq := phiGold_sq; nlinarith
      _ = (1 - phiGold) ^ k * (1 - phiGold) := by rw [ih]
      _ = (1 - phiGold) ^ (k + 1) := by ring

theorem fibonacci_ratio_binet_error_bound (n : ℕ) (hn : 1 ≤ n) :
    |(fibonacci (n + 1) : ℝ) / (fibonacci n : ℝ) - phiGold| ≤ 1 / (fibonacci n : ℝ) := by
  have hfn_pos_nat : 0 < fibonacci n := by
    cases n with
    | zero => omega
    | succ k =>
      clear hn
      induction k with
      | zero => decide
      | succ m ihm =>
        change 0 < fibonacci (m + 1) + fibonacci m
        omega
  have hfn_pos : (0 : ℝ) < (fibonacci n : ℝ) := by exact_mod_cast hfn_pos_nat
  have heq : (fibonacci (n + 1) : ℝ) / (fibonacci n : ℝ) - phiGold =
      ((1 - phiGold) ^ n) / (fibonacci n : ℝ) := by
    rw [← fibonacci_diff_phi n]
    field_simp [ne_of_gt hfn_pos]
  rw [heq, abs_div, abs_of_pos hfn_pos, abs_pow]
  apply div_le_div_of_nonneg_right _ (le_of_lt hfn_pos)
  have hphi_lo : (1.5 : ℝ) < phiGold := by
    unfold phiGold
    have h5 : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hphi_hi : phiGold < (2 : ℝ) := by
    unfold phiGold
    have h5 : Real.sqrt 5 < (3 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have habs : |1 - phiGold| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  exact pow_le_one₀ (abs_nonneg _) habs

theorem keller_segel_chemotaxis_threshold_pos {D chi rho0 : ℝ}
    (hD : 0 < D) (hchi : 0 < chi) (hrho : 0 < rho0) :
    0 < kellerSegelChemotacticThreshold D chi rho0 := by
  unfold kellerSegelChemotacticThreshold
  positivity

theorem keller_segel_instability_above_threshold {D chi rho0 c0 : ℝ}
    (hD : 0 < D) (hchi : 0 < chi) (hrho : 0 < rho0)
    (hinst : D < chi * rho0 * c0) :
    kellerSegelChemotacticThreshold D chi rho0 < c0 := by
  unfold kellerSegelChemotacticThreshold
  exact (div_lt_iff₀ (mul_pos hchi hrho)).mpr (by linarith)

theorem parastichy_5_8_coprime : Nat.Coprime (fibonacci 5) (fibonacci 6) := by
  exact fibonacci_consecutive_coprime 5

theorem parastichy_8_13_coprime : Nat.Coprime (fibonacci 6) (fibonacci 7) := by
  exact fibonacci_consecutive_coprime 6

theorem parastichy_13_21_coprime : Nat.Coprime (fibonacci 7) (fibonacci 8) := by
  exact fibonacci_consecutive_coprime 7

end
end UHFT.TrackII
