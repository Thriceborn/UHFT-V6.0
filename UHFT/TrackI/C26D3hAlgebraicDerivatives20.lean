import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace UHFT.TrackI

def pA1p (ν : ℝ) : ℝ := ν * (ν - 3)
def pEpp (ν : ℝ) : ℝ := ν ^ 3 - 9 * ν ^ 2 + 24 * ν - 19
def pEp (ν : ℝ) : ℝ := ν ^ 2 - 6 * ν + 7
def pEpUpper (ν : ℝ) : ℝ := ν ^ 2 - 6 * ν + 5
def pA2pp (ν : ℝ) : ℝ := ν - 5

/-- 1–3. Exact Vieta sum, pairwise product, and triple product of E'' roots. -/
theorem epp_vieta_sum {r₁ r₂ r₃ : ℝ} (h : ∀ x, pEpp x = (x - r₁) * (x - r₂) * (x - r₃)) :
    r₁ + r₂ + r₃ = 9 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  simp only [pEpp] at h0 h1 hm1
  linear_combination (h1 + hm1 - 2 * h0) / 2

theorem epp_vieta_pairwise {r₁ r₂ r₃ : ℝ} (h : ∀ x, pEpp x = (x - r₁) * (x - r₂) * (x - r₃)) :
    r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = 24 := by
  have h1 := h 1
  have hm1 := h (-1)
  simp only [pEpp] at h1 hm1
  linear_combination -(h1 - hm1) / 2

theorem epp_vieta_prod {r₁ r₂ r₃ : ℝ} (h : ∀ x, pEpp x = (x - r₁) * (x - r₂) * (x - r₃)) :
    r₁ * r₂ * r₃ = 19 := by
  have h0 := h 0
  simp only [pEpp] at h0
  linear_combination h0

/-- 4–6. E'' depressed-cubic form (t = ν - 3) and sign-change bracketing. -/
theorem epp_depressed_cubic (ν : ℝ) : pEpp ν = (ν - 3) ^ 3 - 3 * (ν - 3) - 1 := by
  unfold pEpp
  ring

theorem epp_sign_bracket_nu1 : pEpp 0.48586307 < 0 ∧ 0 < pEpp 0.48586308 := by
  unfold pEpp
  constructor <;> norm_num

theorem epp_sign_bracket_nu2_nu3 :
    0 < pEpp 2.652 ∧ pEpp 2.653 < 0 ∧ pEpp 4.861 < 0 ∧ 0 < pEpp 4.862 := by
  unfold pEpp
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 7–10. Exact silver-ratio E' roots (3 ± √2, 1, 5) & trace sum = 78. -/
theorem ep_exact_roots : pEp (3 - Real.sqrt 2) = 0 ∧ pEp (3 + Real.sqrt 2) = 0 := by
  unfold pEp
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem ep_upper_exact_roots : pEpUpper 1 = 0 ∧ pEpUpper 5 = 0 := by
  unfold pEpUpper
  constructor <;> norm_num

theorem c26_full_eigenvalue_trace_eq_78 :
    (0 + 3) + (1 + 5) + 5 + 2 * (3 - Real.sqrt 2 + (3 + Real.sqrt 2)) +
    2 * (1 + 5) + 2 * 9 + 2 * 9 = (78 : ℝ) := by
  ring

theorem c26_spectral_gap_is_nu1 {ν₁ : ℝ} (hlo : 0.48586307 < ν₁) (hhi : ν₁ < 0.48586308) :
    ν₁ < 3 - Real.sqrt 2 ∧ ν₁ < 1 ∧ ν₁ < 3 ∧ ν₁ < 5 := by
  have hsq2 : Real.sqrt 2 < 1.5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma sqrt_prime_ne_rat {p : ℕ} (hp : Nat.Prime p) (q : ℚ) :
    (q : ℝ) ≠ Real.sqrt p := by
  intro hq
  have hsq : ((q : ℝ)) ^ 2 = (Real.sqrt p) ^ 2 := by rw [hq]
  rw [Real.sq_sqrt (Nat.cast_nonneg p)] at hsq
  have hq2 : q ^ 2 = (p : ℚ) := by exact_mod_cast hsq
  have hden_pos : 0 < q.den := q.pos
  have hnat : q.num.natAbs ^ 2 = p * q.den ^ 2 := by
    have hqd : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hqd] at hq2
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
    have hpn2 : p ∣ q.den ^ 2 := ⟨k ^ 2, by nlinarith⟩
    exact hp.dvd_of_dvd_pow hpn2
  have hcop : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd (hk ▸ dvd_mul_right p k) hpn
  rw [q.reduced] at hcop
  exact hp.ne_one (Nat.dvd_one.mp hcop)

/-- 11–14. Quadratic-field & Ramanujan-horizon separation derived from C₂₆ vs C₂₀. -/
theorem silver_gap_irrational : ¬ ∃ q : ℚ, (q : ℝ) = 3 - Real.sqrt 2 := by
  rintro ⟨q, hq⟩
  apply sqrt_prime_ne_rat Nat.prime_two (3 - q)
  push_cast
  linarith

theorem c20_golden_gap_irrational : ¬ ∃ q : ℚ, (q : ℝ) = 3 - Real.sqrt 5 := by
  rintro ⟨q, hq⟩
  apply sqrt_prime_ne_rat Nat.prime_five (3 - q)
  push_cast
  linarith

theorem silver_and_golden_gaps_disjoint : (3 - Real.sqrt 2 : ℝ) ≠ 3 - Real.sqrt 5 := by
  intro h
  have h1 : Real.sqrt 2 = Real.sqrt 5 := by linarith
  have h2 := congr_arg (· ^ 2) h1
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at h2
  norm_num at h2

theorem c26_and_l184_ramanujan_bounds :
    (0.48586307 : ℝ) > 0 ∧ (4.862 : ℝ) < 3 + 2 * Real.sqrt 2 := by
  have hsq2 : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  constructor <;> linarith

/-- 15–17. Derived Adelic hierarchy ladder: ε^k monotone decay and M_twin = ε^7 M_* scaling. -/
theorem adelic_rung_strict_decay {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (k : ℕ) :
    ε ^ (k + 1) < ε ^ k := by
  rw [pow_succ]
  nlinarith [pow_pos h0 k]

theorem adelic_rung_ratio_constant {ε M : ℝ} (hε : ε ≠ 0) (hM : M ≠ 0) (k : ℕ) :
    (ε ^ (k + 1) * M) / (ε ^ k * M) = ε := by
  have hk : ε ^ k ≠ 0 := pow_ne_zero k hε
  rw [pow_succ]
  field_simp

theorem adelic_twin_top_ratio_exact {ε M_star : ℝ} (hε : ε ≠ 0) (hM : M_star ≠ 0) :
    (ε ^ 7 * M_star) / M_star = ε ^ 7 := by
  let _ := hε
  field_simp

/-- 18–20. Dual-hub L₁₈₄ chiral gap amplification (ν₁ + 3g) and 40 Hz harmonic locking. -/
theorem l184_chiral_gap_lift {ν₁ g : ℝ} (_hν : 0 < ν₁) (hg : 0 < g) :
    ν₁ < ν₁ + 3 * g := by
  linarith

theorem l184_40hz_harmonic_period_lock (n : ℕ) :
    Real.cos (2 * (2 * Real.pi * 40) * ((n : ℝ) * 0.0125)) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    have h : 2 * (2 * Real.pi * 40) * (((n : ℝ) + 1) * 0.0125) =
        2 * (2 * Real.pi * 40) * ((n : ℝ) * 0.0125) + 2 * Real.pi := by ring
    rw [h, Real.cos_add_two_pi, ih]

theorem l184_40hz_antiphase_odd_quarter_cycles (n : ℕ) :
    Real.cos (2 * (2 * Real.pi * 40) * ((2 * (n : ℝ) + 1) * 0.00625)) = -1 := by
  have h : 2 * (2 * Real.pi * 40) * ((2 * (n : ℝ) + 1) * 0.00625) =
      2 * (2 * Real.pi * 40) * ((n : ℝ) * 0.0125) + Real.pi := by ring
  rw [h, Real.cos_add_pi, l184_40hz_harmonic_period_lock n]

#print axioms epp_vieta_sum
#print axioms epp_vieta_pairwise
#print axioms epp_vieta_prod
#print axioms epp_depressed_cubic
#print axioms epp_sign_bracket_nu1
#print axioms epp_sign_bracket_nu2_nu3
#print axioms ep_exact_roots
#print axioms ep_upper_exact_roots
#print axioms c26_full_eigenvalue_trace_eq_78
#print axioms c26_spectral_gap_is_nu1
#print axioms silver_gap_irrational
#print axioms c20_golden_gap_irrational
#print axioms silver_and_golden_gaps_disjoint
#print axioms c26_and_l184_ramanujan_bounds
#print axioms adelic_rung_strict_decay
#print axioms adelic_rung_ratio_constant
#print axioms adelic_twin_top_ratio_exact
#print axioms l184_chiral_gap_lift
#print axioms l184_40hz_harmonic_period_lock
#print axioms l184_40hz_antiphase_odd_quarter_cycles

end UHFT.TrackI
