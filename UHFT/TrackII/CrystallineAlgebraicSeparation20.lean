import Mathlib.Tactic
import Mathlib.NumberTheory.Real.Irrational

namespace UHFT.TrackII
noncomputable section

/-- Minimal polynomial P(ν) = ν³ - 8ν² + 16ν - 6 of ν₁^(26)(A₂''). -/
def nu1Cubic (x : ℝ) : ℝ := x ^ 3 - 8 * x ^ 2 + 16 * x - 6

/-- Golden ratio φ = (1 + √5) / 2. -/
def phiGolden : ℝ := (1 + Real.sqrt 5) / 2

/-- Critical H₄ → C₄v star-hub coupling w_crit = √2 - 1. -/
def wCrit : ℝ := Real.sqrt 2 - 1

/-- Upper passband eigenvalue ν_max^(26) = 4 + √2. -/
def c26UpperBound : ℝ := 4 + Real.sqrt 2

/-- Lower Ramanujan 3-regular bound 3 - 2√2. -/
def ramanujanLo : ℝ := 3 - 2 * Real.sqrt 2

/-- Upper Ramanujan 3-regular bound 3 + 2√2. -/
def ramanujanHi : ℝ := 3 + 2 * Real.sqrt 2

/-- Certified lower bracket of ν₁^(26). -/
def c26CanonicalNu1Lo : ℝ := 0.48586307

/-- Certified upper bracket of ν₁^(26). -/
def c26CanonicalNu1Hi : ℝ := 0.48586308

theorem nu1_cubic_sign_change :
    nu1Cubic c26CanonicalNu1Lo < 0 ∧ 0 < nu1Cubic c26CanonicalNu1Hi := by
  norm_num [nu1Cubic, c26CanonicalNu1Lo, c26CanonicalNu1Hi]

theorem nu1_cubic_no_rational_root :
    ∀ q : ℚ, nu1Cubic (q : ℝ) ≠ 0 := by
  intro q hq
  have hq' : q ^ 3 - 8 * q ^ 2 + 16 * q - 6 = 0 := by
    have hcast : ((q ^ 3 - 8 * q ^ 2 + 16 * q - 6 : ℚ) : ℝ) = 0 := by
      push_cast
      simpa [nu1Cubic] using hq
    exact_mod_cast hcast
  let a : ℤ := q.num
  let b : ℤ := (q.den : ℤ)
  have hb_pos : 0 < b := Int.natCast_pos.mpr q.pos
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hb_pos)
  have hq_eq : q = (a : ℚ) / (b : ℚ) := (Rat.num_div_den q).symm
  rw [hq_eq] at hq'
  have hint : a ^ 3 - 8 * a ^ 2 * b + 16 * a * b ^ 2 - 6 * b ^ 3 = 0 := by
    have hmul : (((a ^ 3 - 8 * a ^ 2 * b + 16 * a * b ^ 2 - 6 * b ^ 3 : ℤ) : ℚ)) = 0 := by
      push_cast
      field_simp [hb_ne] at hq'
      linarith [hq']
    exact_mod_cast hmul
  have hcop : IsCoprime a b := Int.isCoprime_iff_nat_coprime.mpr q.reduced
  have hcop3 : IsCoprime (a ^ 3) b := hcop.pow_left
  have hb_dvd : b ∣ a ^ 3 := ⟨8 * a ^ 2 - 16 * a * b + 6 * b ^ 2, by linarith⟩
  have hb_unit : IsUnit b := hcop3.isUnit_of_dvd' hb_dvd (dvd_refl b)
  have hb1 : b = 1 := by
    rcases Int.isUnit_iff.mp hb_unit with rfl | rfl
    · rfl
    · omega
  rw [hb1] at hint
  have hfac : a * (a ^ 2 - 8 * a + 16) = 6 := by linarith
  have ha_dvd : a ∣ 6 := ⟨a ^ 2 - 8 * a + 16, hfac.symm⟩
  have ha_le : a ≤ 6 := Int.le_of_dvd (by norm_num) ha_dvd
  have ha_ge : -6 ≤ a := by
    have hneg : -a ∣ 6 := neg_dvd.mpr ha_dvd
    linarith [Int.le_of_dvd (by norm_num) hneg]
  interval_cases a <;> norm_num at hint

theorem sqrt2_irrational : Irrational (Real.sqrt 2) := by
  exact irrational_sqrt_two

theorem sqrt5_irrational : Irrational (Real.sqrt 5) := by
  exact Nat.Prime.irrational_sqrt (by norm_num)

theorem phi_satisfies_golden_quadratic :
    phiGolden ^ 2 - phiGolden - 1 = 0 := by
  unfold phiGolden
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem wCrit_satisfies_silver_quadratic :
    wCrit ^ 2 + 2 * wCrit - 1 = 0 := by
  unfold wCrit
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem c26_upper_bound_in_ramanujan_window :
    ramanujanLo ≤ c26UpperBound ∧ c26UpperBound ≤ ramanujanHi := by
  unfold ramanujanLo ramanujanHi c26UpperBound
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

theorem c26_nu1_in_ramanujan_window {nu1 : ℝ}
    (hlo : c26CanonicalNu1Lo ≤ nu1) (hhi : nu1 ≤ c26CanonicalNu1Hi) :
    ramanujanLo < nu1 ∧ nu1 < ramanujanHi := by
  unfold ramanujanLo ramanujanHi c26CanonicalNu1Lo c26CanonicalNu1Hi at *
  have h2_lo : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.414)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2_hi : Real.sqrt 2 < (1.415 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.415)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

theorem c20_dodecahedron_gap_eq :
    (3 : ℝ) - Real.sqrt 5 = 2 * (2 - phiGolden) := by
  unfold phiGolden
  ring

theorem c20_gap_gt_c26_nu1 {nu1 : ℝ} (hhi : nu1 ≤ c26CanonicalNu1Hi) :
    nu1 < (3 : ℝ) - Real.sqrt 5 := by
  unfold c26CanonicalNu1Hi at hhi
  have h5_hi : Real.sqrt 5 < (2.237 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.237)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma two_sq_ne_five_sq_nat : ∀ s m n : ℕ, m + n = s → n ≠ 0 → 2 * m ^ 2 ≠ 5 * n ^ 2 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro m n hsum hn heq
    have hm0 : m ≠ 0 := by
      intro hm; subst hm; simp at heq; exact hn heq
    have hn_even : m % 2 = 0 ∨ n % 2 = 0 := by omega
    have h2n : n % 2 = 0 := by
      have : (2 * m ^ 2) % 2 = 0 := by omega
      rw [heq] at this
      have hsq : n ^ 2 % 2 = 0 := by omega
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · exact h0
      · exfalso
        have : n ^ 2 % 2 = 1 := by simp [pow_two, Nat.mul_mod, h1]
        omega
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h2n
    have hk0 : k ≠ 0 := by omega
    have heq2 : m ^ 2 = 10 * k ^ 2 := by linarith
    have hm_even : m % 2 = 0 := by
      have hsq : m ^ 2 % 2 = 0 := by rw [heq2]; omega
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · exact h0
      · exfalso
        have : m ^ 2 % 2 = 1 := by simp [pow_two, Nat.mul_mod, h1]
        omega
    obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hm_even
    have heq3 : 2 * k ^ 2 = 5 * j ^ 2 := by linarith
    have hj0 : j ≠ 0 := by
      intro hj; subst hj; simp at heq3; exact hk0 heq3
    exact ih (k + j) (by omega) k j rfl hj0 heq3

private lemma two_sq_ne_five_sq (p q : ℤ) (hq : q ≠ 0) : 2 * p ^ 2 ≠ 5 * q ^ 2 := by
  intro heq
  have hnat : 2 * p.natAbs ^ 2 = 5 * q.natAbs ^ 2 := by
    have h1 : ((2 * p.natAbs ^ 2 : ℕ) : ℤ) = ((5 * q.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; simp only [sq_abs]; exact heq
    exact_mod_cast h1
  exact two_sq_ne_five_sq_nat (p.natAbs + q.natAbs) p.natAbs q.natAbs rfl (Int.natAbs_ne_zero.mpr hq) hnat

theorem phi_and_sqrt2_Q_linearly_independent (a b c : ℚ)
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 5 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : ((5 * c ^ 2 - a ^ 2 - 2 * b ^ 2 : ℚ) : ℝ) = ((2 * a * b : ℚ) : ℝ) * Real.sqrt 2 := by
    have hiso : (c : ℝ) * Real.sqrt 5 = -((a : ℝ) + (b : ℝ) * Real.sqrt 2) := by linarith
    have h1 := congrArg (fun x : ℝ => x ^ 2) hiso
    simp only at h1
    rw [mul_pow, h5] at h1
    push_cast
    nlinarith [h2]
  by_cases hab : a * b = 0
  · rcases mul_eq_zero.mp hab with ha | hb
    · subst ha
      have hrat : 5 * c ^ 2 - 2 * b ^ 2 = 0 := by
        have hsq0 : ((5 * c ^ 2 - 2 * b ^ 2 : ℚ) : ℝ) = 0 := by
          push_cast at hsq ⊢
          linarith [hsq]
        exact_mod_cast hsq0
      have hc0 : c = 0 := by
        by_contra hc
        have hbc : 2 * b ^ 2 = 5 * c ^ 2 := by linarith
        let x : ℚ := b / c
        have hx : 2 * x ^ 2 = 5 := by
          dsimp [x]; field_simp [hc]; linarith
        have hnum : 2 * x.num ^ 2 = 5 * (x.den : ℤ) ^ 2 := by
          have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
          rw [hx_eq] at hx
          have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.pos.ne'
          have hmul : (((2 * x.num ^ 2 - 5 * (x.den : ℤ) ^ 2 : ℤ) : ℚ)) = 0 := by
            push_cast
            field_simp [hden] at hx
            linarith [hx]
          have hmulZ : 2 * x.num ^ 2 - 5 * (x.den : ℤ) ^ 2 = 0 := by exact_mod_cast hmul
          linarith
        exact two_sq_ne_five_sq x.num x.den (by exact_mod_cast x.pos.ne') hnum
      subst hc0
      have hb0 : b = 0 := by nlinarith
      exact ⟨rfl, hb0, rfl⟩
    · subst hb
      simp only [Rat.cast_zero, zero_mul, add_zero] at h
      by_cases hc : c = 0
      · subst hc
        simp only [Rat.cast_zero, zero_mul, add_zero] at h
        have ha0 : a = 0 := by exact_mod_cast h
        exact ⟨ha0, rfl, rfl⟩
      · exfalso
        have h5eq : Real.sqrt 5 = ((-a / c : ℚ) : ℝ) := by
          push_cast
          have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
          field_simp [hcR]
          linarith
        exact sqrt5_irrational.ne_rat (-a / c) h5eq
  · exfalso
    have h2ab : (2 * a * b : ℚ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hab)) (right_ne_zero_of_mul hab)
    have h2abR : ((2 * a * b : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h2ab
    have h2eq : Real.sqrt 2 = (((5 * c ^ 2 - a ^ 2 - 2 * b ^ 2) / (2 * a * b) : ℚ) : ℝ) := by
      push_cast
      push_cast at hsq
      field_simp [h2abR]
      linarith [hsq]
    exact irrational_sqrt_two.ne_rat _ h2eq

theorem wCrit_not_in_Q_phi :
    ∀ a b : ℚ, wCrit ≠ (a : ℝ) + (b : ℝ) * phiGolden := by
  intro a b h
  unfold wCrit phiGolden at h
  have hlin : ((a + b / 2 + 1 : ℚ) : ℝ) + ((-1 : ℚ) : ℝ) * Real.sqrt 2 + ((b / 2 : ℚ) : ℝ) * Real.sqrt 5 = 0 := by
    push_cast
    linarith
  have h0 := phi_and_sqrt2_Q_linearly_independent (a + b / 2 + 1) (-1) (b / 2) hlin
  norm_num at h0

theorem phi_not_in_Q_sqrt2 :
    ∀ a b : ℚ, phiGolden ≠ (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
  intro a b h
  unfold phiGolden at h
  have hlin : ((a - 1 / 2 : ℚ) : ℝ) + ((b : ℚ) : ℝ) * Real.sqrt 2 + ((-1 / 2 : ℚ) : ℝ) * Real.sqrt 5 = 0 := by
    push_cast
    linarith
  have h0 := phi_and_sqrt2_Q_linearly_independent (a - 1 / 2) b (-1 / 2) hlin
  norm_num at h0

theorem ramanujan_window_width :
    ramanujanHi - ramanujanLo = 4 * Real.sqrt 2 := by
  unfold ramanujanHi ramanujanLo
  ring

theorem ramanujan_window_midpoint :
    (ramanujanLo + ramanujanHi) / 2 = 3 := by
  unfold ramanujanHi ramanujanLo
  ring

theorem c26_upper_bound_gt_five : (5 : ℝ) < c26UpperBound := by
  unfold c26UpperBound
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem c26_upper_bound_lt_six : c26UpperBound < (6 : ℝ) := by
  unfold c26UpperBound
  have h2 : Real.sqrt 2 < (2 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem wCrit_bounds : (0.414 : ℝ) < wCrit ∧ wCrit < (0.415 : ℝ) := by
  unfold wCrit
  have h2_lo : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.414)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2_hi : Real.sqrt 2 < (1.415 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.415)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

theorem phi_bounds : (1.618 : ℝ) < phiGolden ∧ phiGolden < (1.619 : ℝ) := by
  unfold phiGolden
  have h5_lo : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5_hi : Real.sqrt 5 < (2.238 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.238)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

theorem nu1_bracket_width :
    c26CanonicalNu1Hi - c26CanonicalNu1Lo = (1e-8 : ℝ) := by
  norm_num [c26CanonicalNu1Hi, c26CanonicalNu1Lo]

end
end UHFT.TrackII
