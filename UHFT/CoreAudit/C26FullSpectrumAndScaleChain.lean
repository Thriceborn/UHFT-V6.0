import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace UHFT.CoreAudit

/-- Mirror-odd E'' cubic characteristic polynomial on C₂₆(D₃ₕ): P_E''(ν) = ν³ - 9ν² + 24ν - 19. -/
def eDoublePrimeCubic (ν : ℝ) : ℝ := ν ^ 3 - 9 * ν ^ 2 + 24 * ν - 19

/-- C₂₆(D₃ₕ) spectral suppression ratio ε(ν₁) = exp(-2π / (3ν₁)) and α_scale(ν₁) = 1 / ε(ν₁). -/
noncomputable def spectralEps (ν₁ : ℝ) : ℝ := Real.exp (-2 * Real.pi / (3 * ν₁))
noncomputable def alphaScale (ν₁ : ℝ) : ℝ := (spectralEps ν₁)⁻¹

private lemma eDoublePrime_of_cos_three_mul {θ : ℝ} (h3 : Real.cos (3 * θ) = -1 / 2) :
    eDoublePrimeCubic (3 - 2 * Real.cos θ) = 0 := by
  have htriple : 4 * Real.cos θ ^ 3 - 3 * Real.cos θ = -1 / 2 := by
    rw [← Real.cos_three_mul, h3]
  unfold eDoublePrimeCubic
  linear_combination -2 * htriple

/-- 1. Exact E'' 9-fold trigonometric roots: for k ∈ {1, 2, 4},
       ν_k = 3 - 2 cos(2πk / 9) is an exact root of ν³ - 9ν² + 24ν - 19 = 0. -/
theorem c26_eDoublePrime_trig_roots :
    eDoublePrimeCubic (3 - 2 * Real.cos (2 * Real.pi / 9)) = 0 ∧
    eDoublePrimeCubic (3 - 2 * Real.cos (4 * Real.pi / 9)) = 0 ∧
    eDoublePrimeCubic (3 - 2 * Real.cos (8 * Real.pi / 9)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · apply eDoublePrime_of_cos_three_mul
    rw [show 3 * (2 * Real.pi / 9) = Real.pi - Real.pi / 3 by ring]
    rw [Real.cos_sub, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    ring
  · apply eDoublePrime_of_cos_three_mul
    rw [show 3 * (4 * Real.pi / 9) = Real.pi + Real.pi / 3 by ring]
    rw [Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    ring
  · apply eDoublePrime_of_cos_three_mul
    rw [show 3 * (8 * Real.pi / 9) = 2 * Real.pi + (Real.pi - Real.pi / 3) by ring]
    rw [Real.cos_add, Real.cos_two_pi, Real.sin_two_pi]
    rw [Real.cos_sub, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    ring

private lemma exp_pos_quarter_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.exp x - ∑ i ∈ Finset.range 8, x ^ i / (Nat.factorial i : ℝ)| ≤
      x ^ 8 * ((8 + 1 : ℝ) / ((Nat.factorial 8 : ℝ) * 8)) := by
  have h := Real.exp_bound (x := x) (n := 8) (by simpa [abs_of_nonneg hx0] using hx1) (by norm_num)
  simpa [abs_of_nonneg hx0] using h

/-- 2. C₂₀(Iₕ) → C₂₆(D₃ₕ) gap compression & hierarchy jump:
       For ν₁ ∈ (0.48586307, 0.48586308), ν₁ < 3 - √5 (C₂₀ gap) and
       ε(ν₁) ∈ (0.013424, 0.013425), with α_scale(ν₁) ∈ (74.48, 74.50). -/
theorem c26_scale_suppression_bracket {ν₁ : ℝ}
    (hlo : (0.48586307 : ℝ) < ν₁) (hhi : ν₁ < (0.48586308 : ℝ)) :
    ν₁ < 3 - Real.sqrt 5 ∧
    (0.013424 : ℝ) < spectralEps ν₁ ∧ spectralEps ν₁ < (0.013425 : ℝ) ∧
    (74.48 : ℝ) < alphaScale ν₁ ∧ alphaScale ν₁ < (74.50 : ℝ) := by
  have hsqrt5 : Real.sqrt 5 < 2.51413692 := by
    by_contra h
    push Not at h
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    nlinarith
  have h1 : ν₁ < 3 - Real.sqrt 5 := by linarith
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hy_lo : (4.310668 : ℝ) < 2 * Real.pi / (3 * ν₁) := by
    have hnum : (2 * 3.141592 : ℝ) < 2 * Real.pi := by linarith
    have hden : 3 * ν₁ < 3 * (0.48586308 : ℝ) := by linarith
    have hdiv : 2 * (3.141592 : ℝ) / (3 * 0.48586308) < 2 * Real.pi / (3 * ν₁) := by
      exact div_lt_div₀ hnum hden.le (by positivity) (by positivity)
    linarith [hdiv, show (4.310668 : ℝ) < 2 * (3.141592 : ℝ) / (3 * 0.48586308) by norm_num]
  have hy_hi : 2 * Real.pi / (3 * ν₁) < (4.310670 : ℝ) := by
    have hnum : 2 * Real.pi < (2 * 3.141593 : ℝ) := by linarith
    have hden : 3 * (0.48586307 : ℝ) < 3 * ν₁ := by linarith
    have hdiv : 2 * Real.pi / (3 * ν₁) < 2 * (3.141593 : ℝ) / (3 * 0.48586307) := by
      exact div_lt_div₀ hnum hden.le (by positivity) (by positivity)
    linarith [hdiv, show 2 * (3.141593 : ℝ) / (3 * 0.48586307) < (4.310670 : ℝ) by norm_num]
  have hexp_lo_val : (74.4879 : ℝ) < Real.exp (4.310668 : ℝ) := by
    have hb := exp_pos_quarter_bounds (x := (4.310668 : ℝ) / 8) (by norm_num) (by norm_num)
    have hsub : (1.7140342 : ℝ) < Real.exp ((4.310668 : ℝ) / 8) := by
      have hpoly : (1.7140345 : ℝ) <
          ∑ i ∈ Finset.range 8, ((4.310668 : ℝ) / 8) ^ i / (Nat.factorial i : ℝ) := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      have herr : ((4.310668 : ℝ) / 8) ^ 8 * ((8 + 1 : ℝ) / ((Nat.factorial 8 : ℝ) * 8)) <
          (0.0000003 : ℝ) := by
        simp [Nat.factorial]; norm_num
      linarith [abs_sub_le_iff.mp hb |>.2]
    have hpow : (1.7140342 : ℝ) ^ 8 ≤ (Real.exp ((4.310668 : ℝ) / 8)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) hsub.le 8
    have hexp8 : (Real.exp ((4.310668 : ℝ) / 8)) ^ 8 = Real.exp (4.310668 : ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp8] at hpow
    linarith [hpow, show (74.4879 : ℝ) < (1.7140342 : ℝ) ^ 8 by norm_num]
  have hexp_hi_val : Real.exp (4.310670 : ℝ) < (74.4934 : ℝ) := by
    have hb := exp_pos_quarter_bounds (x := (4.310670 : ℝ) / 8) (by norm_num) (by norm_num)
    have hsub : Real.exp ((4.310670 : ℝ) / 8) < (1.7140351 : ℝ) := by
      have hpoly : ∑ i ∈ Finset.range 8, ((4.310670 : ℝ) / 8) ^ i / (Nat.factorial i : ℝ) <
          (1.7140348 : ℝ) := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      have herr : ((4.310670 : ℝ) / 8) ^ 8 * ((8 + 1 : ℝ) / ((Nat.factorial 8 : ℝ) * 8)) <
          (0.0000003 : ℝ) := by
        simp [Nat.factorial]; norm_num
      linarith [abs_sub_le_iff.mp hb |>.1]
    have hpow : (Real.exp ((4.310670 : ℝ) / 8)) ^ 8 ≤ (1.7140351 : ℝ) ^ 8 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hsub.le 8
    have hexp8 : (Real.exp ((4.310670 : ℝ) / 8)) ^ 8 = Real.exp (4.310670 : ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp8] at hpow
    linarith [hpow, show (1.7140351 : ℝ) ^ 8 < (74.4934 : ℝ) by norm_num]
  have h_alpha_lo : (74.4879 : ℝ) < alphaScale ν₁ := by
    unfold alphaScale spectralEps
    rw [show -2 * Real.pi / (3 * ν₁) = -(2 * Real.pi / (3 * ν₁)) by ring, Real.exp_neg, inv_inv]
    exact lt_trans hexp_lo_val (Real.exp_lt_exp.mpr hy_lo)
  have h_alpha_hi : alphaScale ν₁ < (74.4934 : ℝ) := by
    unfold alphaScale spectralEps
    rw [show -2 * Real.pi / (3 * ν₁) = -(2 * Real.pi / (3 * ν₁)) by ring, Real.exp_neg, inv_inv]
    exact lt_trans (Real.exp_lt_exp.mpr hy_hi) hexp_hi_val
  have heps_eq : spectralEps ν₁ = (alphaScale ν₁)⁻¹ := by
    unfold alphaScale
    rw [inv_inv]
  have heps_lo : (0.013424 : ℝ) < spectralEps ν₁ := by
    rw [heps_eq]
    have hinv : (74.4934 : ℝ)⁻¹ < (alphaScale ν₁)⁻¹ :=
      inv_lt_inv₀ (by positivity) (lt_trans (by norm_num) h_alpha_lo) |>.mpr h_alpha_hi
    linarith [hinv, show (0.013424 : ℝ) < (74.4934 : ℝ)⁻¹ by norm_num]
  have heps_hi : spectralEps ν₁ < (0.013425 : ℝ) := by
    rw [heps_eq]
    have hinv : (alphaScale ν₁)⁻¹ < (74.4879 : ℝ)⁻¹ :=
      inv_lt_inv₀ (lt_trans (by norm_num) h_alpha_lo) (by positivity) |>.mpr h_alpha_lo
    linarith [hinv, show (74.4879 : ℝ)⁻¹ < (0.013425 : ℝ) by norm_num]
  exact ⟨h1, heps_lo, heps_hi, by linarith, by linarith⟩

private lemma sqrt_prime_ne_rat (p : ℕ) (hp : Nat.Prime p) (q : ℚ) : (q : ℝ) ≠ Real.sqrt p := by
  intro hq
  have hsq : (q : ℝ) ^ 2 = (Real.sqrt p) ^ 2 := by rw [hq]
  rw [Real.sq_sqrt (Nat.cast_nonneg p)] at hsq
  have hq2 : q ^ 2 = (p : ℚ) := by exact_mod_cast hsq
  have hden_pos : 0 < q.den := q.pos
  have hnat : q.num.natAbs ^ 2 = p * q.den ^ 2 := by
    have hr : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hr] at hq2
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have hz : q.num ^ 2 = (p : ℤ) * (q.den : ℤ) ^ 2 := by
      exact_mod_cast (by field_simp [hd] at hq2; linarith : (q.num : ℚ) ^ 2 = (p : ℚ) * (q.den : ℚ) ^ 2)
    have habs := congr_arg Int.natAbs hz
    simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
  have hpm : p ∣ q.num.natAbs := hp.dvd_of_dvd_pow ⟨q.den ^ 2, hnat⟩
  rcases hpm with ⟨k, hk⟩
  have hpn : p ∣ q.den := by
    rw [hk] at hnat
    have hp_pos : 0 < p := hp.pos
    have h1 : p * (p * k ^ 2) = p * q.den ^ 2 := by linarith
    have h2 : p * k ^ 2 = q.den ^ 2 := Nat.eq_of_mul_eq_mul_left hp_pos h1
    exact hp.dvd_of_dvd_pow ⟨k ^ 2, h2.symm⟩
  have hcop : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd (hk ▸ dvd_mul_right p k) hpn
  rw [q.reduced] at hcop
  exact hp.not_dvd_one hcop

/-- 3. Algebraic field separation: √5 ∉ ℚ(√2) (there exist no rationals a, b with a + b√2 = √5),
       certifying that C₂₀/H₄ golden-ratio eigenvalues and C₂₆ silver-ratio bounds live in distinct quadratic fields. -/
theorem sqrt5_not_in_Q_sqrt2 :
    ¬ ∃ a b : ℚ, (a : ℝ) + (b : ℝ) * Real.sqrt 2 = Real.sqrt 5 := by
  rintro ⟨a, b, hab⟩
  by_cases hb : b = 0
  · subst hb
    simp only [Rat.cast_zero, zero_mul, add_zero] at hab
    exact sqrt_prime_ne_rat 5 Nat.prime_five a hab
  · by_cases ha : a = 0
    · subst ha
      simp only [Rat.cast_zero, zero_add] at hab
      have hsq : ((b : ℝ) * Real.sqrt 2) ^ 2 = (Real.sqrt 5) ^ 2 := by rw [hab]
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
      have hq : 2 * b ^ 2 = 5 := by exact_mod_cast (by linarith : (2 : ℝ) * (b : ℝ) ^ 2 = 5)
      have hden_pos : 0 < b.den := b.pos
      have hnat : 2 * b.num.natAbs ^ 2 = 5 * b.den ^ 2 := by
        have hq2 : (b : ℚ) = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
        rw [hq2] at hq
        have hd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
        have hz : 2 * b.num ^ 2 = 5 * (b.den : ℤ) ^ 2 := by
          exact_mod_cast (by field_simp [hd] at hq; linarith : (2 : ℚ) * (b.num : ℚ) ^ 2 = 5 * (b.den : ℚ) ^ 2)
        have habs := congr_arg Int.natAbs hz
        simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
      have h5m : 5 ∣ b.num.natAbs := by
        have h5_2m : 5 ∣ 2 * b.num.natAbs ^ 2 := ⟨b.den ^ 2, hnat⟩
        rcases Nat.prime_five.dvd_mul.mp h5_2m with h52 | h5m2
        · omega
        · exact Nat.prime_five.dvd_of_dvd_pow h5m2
      rcases h5m with ⟨k, hk⟩
      have h5n : 5 ∣ b.den := by
        rw [hk] at hnat
        have h5n2 : 5 ∣ b.den ^ 2 := ⟨2 * k ^ 2, by linarith⟩
        exact Nat.prime_five.dvd_of_dvd_pow h5n2
      have hcop : 5 ∣ Nat.gcd b.num.natAbs b.den := Nat.dvd_gcd (hk ▸ dvd_mul_right 5 k) h5n
      rw [b.reduced] at hcop
      omega
    · have hsq : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ 2 = (Real.sqrt 5) ^ 2 := by rw [hab]
      rw [Real.sq_sqrt (by norm_num)] at hsq
      have hsq2 : ((a : ℝ) ^ 2 + 2 * (b : ℝ) ^ 2 - 5) + (2 * (a : ℝ) * (b : ℝ)) * Real.sqrt 2 = 0 := by
        have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith
      have h2ab : (2 * a * b : ℚ) ≠ 0 := by
        intro h0
        rcases mul_eq_zero.mp h0 with h2a | hb0
        · rcases mul_eq_zero.mp h2a with h2 | ha0
          · norm_num at h2
          · exact ha ha0
        · exact hb hb0
      have hr : ((-(a ^ 2 + 2 * b ^ 2 - 5) / (2 * a * b) : ℚ) : ℝ) = Real.sqrt 2 := by
        push_cast
        have h2abR : (2 : ℝ) * (a : ℝ) * (b : ℝ) ≠ 0 := by exact_mod_cast h2ab
        field_simp [h2abR]
        linarith
      exact sqrt_prime_ne_rat 2 Nat.prime_two (-(a ^ 2 + 2 * b ^ 2 - 5) / (2 * a * b)) hr

/-- 4. Exact continuous scale-index identity for the Z₃ twin-top mass m_twin = ε⁷ M_*:
       ln(m_twin / M_*) / ln(ε) = 7 whenever 0 < ε < 1 and 0 < M_*. -/
theorem twin_top_continuous_index_exact {ε M_star : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hM : 0 < M_star) :
    Real.log (ε ^ 7 * M_star / M_star) / Real.log ε = 7 := by
  rw [mul_div_cancel_right₀ _ hM.ne', Real.log_pow]
  have hlog : Real.log ε ≠ 0 := (Real.log_neg hε0 hε1).ne
  field_simp [hlog]

#print axioms c26_eDoublePrime_trig_roots
#print axioms c26_scale_suppression_bracket
#print axioms sqrt5_not_in_Q_sqrt2
#print axioms twin_top_continuous_index_exact

end UHFT.CoreAudit
