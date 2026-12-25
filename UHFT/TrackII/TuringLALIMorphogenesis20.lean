import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

namespace UHFT.TrackII
noncomputable section

/-- Trace of the homogeneous 2×2 reaction Jacobian J. -/
def traceJ (fu gv : ℝ) : ℝ := fu + gv

/-- Determinant of the homogeneous 2×2 reaction Jacobian J. -/
def detJ (fu fv gu gv : ℝ) : ℝ := fu * gv - fv * gu

/-- Spatial mode Jacobian determinant det(J - k² D) at wavenumber k². -/
def dispersionDet (fu fv gu gv D1 D2 k2 : ℝ) : ℝ := (fu - D1 * k2) * (gv - D2 * k2) - fv * gu

/-- Spatial mode Jacobian trace tr(J - k² D). -/
def dispersionTrace (fu gv D1 D2 k2 : ℝ) : ℝ := (fu + gv) - (D1 + D2) * k2

/-- Critical wavenumber squared k_c² minimizing det(J - k² D). -/
def turingCriticalWavenumberSq (fu fv gu gv D1 D2 : ℝ) : ℝ := (D1 * gv + D2 * fu) / (2 * D1 * D2)

/-- Classic Turing LALI diffusion-driven instability conditions. -/
def turingInstabilityConditions (fu fv gu gv D1 D2 : ℝ) : Prop :=
  traceJ fu gv < 0 ∧ 0 < detJ fu fv gu gv ∧ 0 < D1 ∧ 0 < D2 ∧
  0 < D1 * gv + D2 * fu ∧ (2 * Real.sqrt (D1 * D2 * detJ fu fv gu gv) < D1 * gv + D2 * fu)

/-- Inhibitor-to-activator diffusivity ratio d = D_inhib / D_act. -/
def laliDiffusivityRatio (D1 D2 : ℝ) : ℝ := D2 / D1

theorem homogeneous_stability_neg_trace {fu gv D1 D2 k2 : ℝ}
    (htr : traceJ fu gv < 0) (hD1 : 0 < D1) (hD2 : 0 < D2) (hk : 0 ≤ k2) :
    dispersionTrace fu gv D1 D2 k2 < 0 := by
  unfold traceJ at htr
  unfold dispersionTrace
  have hprod : 0 ≤ (D1 + D2) * k2 := by positivity
  linarith

theorem turing_no_oscillatory_instability_at_k {fu gv D1 D2 k2 : ℝ}
    (htr : traceJ fu gv < 0) (hD1 : 0 < D1) (hD2 : 0 < D2) (hk : 0 ≤ k2) :
    dispersionTrace fu gv D1 D2 k2 ≠ 0 := by
  exact ne_of_lt (homogeneous_stability_neg_trace htr hD1 hD2 hk)

theorem turing_zero_k_recovers_homogeneous (fu fv gu gv D1 D2 : ℝ) :
    dispersionDet fu fv gu gv D1 D2 0 = detJ fu fv gu gv := by
  unfold dispersionDet detJ
  ring

theorem turing_opposite_diagonal_signs {fu gv D1 D2 : ℝ}
    (htr : traceJ fu gv < 0) (hpos : 0 < D1 * gv + D2 * fu) (hD1 : 0 < D1) (hD2 : 0 < D2) :
    fu * gv < 0 ∨ (0 < fu ∧ gv < 0) ∨ (fu < 0 ∧ 0 < gv) := by
  unfold traceJ at htr
  by_cases hfu : 0 < fu
  · have hgv : gv < 0 := by linarith
    exact Or.inl (mul_neg_of_pos_of_neg hfu hgv)
  · have hfu_le : fu ≤ 0 := le_of_not_gt hfu
    by_cases hgv : 0 < gv
    · by_cases hfu0 : fu = 0
      · subst hfu0; exfalso; nlinarith
      · have hfu_lt : fu < 0 := lt_of_le_of_ne hfu_le hfu0
        exact Or.inl (mul_neg_of_neg_of_pos hfu_lt hgv)
    · exfalso
      have hgv_le : gv ≤ 0 := le_of_not_gt hgv
      nlinarith

theorem turing_activator_inhibitor_requires_d2_gt_d1 {fu gv D1 D2 : ℝ}
    (htr : traceJ fu gv < 0) (hfu : 0 < fu) (hgv : gv < 0)
    (hD1 : 0 < D1) (hD2 : 0 < D2) (hpos : 0 < D1 * gv + D2 * fu) :
    D1 < D2 := by
  unfold traceJ at htr
  nlinarith

theorem turing_lali_ratio_gt_one {fu gv D1 D2 : ℝ}
    (htr : traceJ fu gv < 0) (hfu : 0 < fu) (hgv : gv < 0)
    (hD1 : 0 < D1) (hD2 : 0 < D2) (hpos : 0 < D1 * gv + D2 * fu) :
    1 < laliDiffusivityRatio D1 D2 := by
  unfold laliDiffusivityRatio
  exact (one_lt_div hD1).mpr (turing_activator_inhibitor_requires_d2_gt_d1 htr hfu hgv hD1 hD2 hpos)

theorem turing_equal_diffusion_cannot_destabilize {fu fv gu gv D : ℝ}
    (htr : traceJ fu gv < 0) (hdet : 0 < detJ fu fv gu gv) (hD : 0 < D) :
    D * gv + D * fu < 0 := by
  unfold traceJ at htr
  nlinarith

theorem turing_equal_diffusion_det_pos {fu fv gu gv D k2 : ℝ}
    (htr : traceJ fu gv < 0) (hdet : 0 < detJ fu fv gu gv) (hD : 0 < D) (hk : 0 ≤ k2) :
    0 < dispersionDet fu fv gu gv D D k2 := by
  unfold dispersionDet detJ at *
  unfold traceJ at htr
  have h1 : (fu - D * k2) * (gv - D * k2) - fv * gu =
      (fu * gv - fv * gu) - (D * fu + D * gv) * k2 + D ^ 2 * k2 ^ 2 := by ring
  rw [h1]
  have h2 : 0 ≤ -(D * fu + D * gv) * k2 := mul_nonneg (by nlinarith) hk
  have h3 : 0 ≤ D ^ 2 * k2 ^ 2 := by positivity
  linarith

theorem turing_critical_k2_pos {fu fv gu gv D1 D2 : ℝ}
    (h : turingInstabilityConditions fu fv gu gv D1 D2) :
    0 < turingCriticalWavenumberSq fu fv gu gv D1 D2 := by
  rcases h with ⟨_, _, hD1, hD2, hpos, _⟩
  unfold turingCriticalWavenumberSq
  exact div_pos hpos (by positivity)

theorem turing_min_det_value (fu fv gu gv D1 D2 : ℝ) (hD1 : 0 < D1) (hD2 : 0 < D2) :
    dispersionDet fu fv gu gv D1 D2 (turingCriticalWavenumberSq fu fv gu gv D1 D2) =
    detJ fu fv gu gv - (D1 * gv + D2 * fu) ^ 2 / (4 * D1 * D2) := by
  unfold dispersionDet detJ turingCriticalWavenumberSq
  have hD10 : D1 ≠ 0 := ne_of_gt hD1
  have hD20 : D2 ≠ 0 := ne_of_gt hD2
  field_simp [hD10, hD20]
  ring

theorem turing_min_det_negative {fu fv gu gv D1 D2 : ℝ}
    (h : turingInstabilityConditions fu fv gu gv D1 D2) :
    dispersionDet fu fv gu gv D1 D2 (turingCriticalWavenumberSq fu fv gu gv D1 D2) < 0 := by
  rcases h with ⟨_, hdet, hD1, hD2, _, hsq⟩
  rw [turing_min_det_value fu fv gu gv D1 D2 hD1 hD2]
  have hpos : 0 ≤ D1 * D2 * detJ fu fv gu gv := by positivity
  have hlt : 4 * (D1 * D2 * detJ fu fv gu gv) < (D1 * gv + D2 * fu) ^ 2 := by
    have hs : (2 * Real.sqrt (D1 * D2 * detJ fu fv gu gv)) ^ 2 < (D1 * gv + D2 * fu) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg (D1 * D2 * detJ fu fv gu gv)]) hsq
    rw [mul_pow, Real.sq_sqrt hpos] at hs
    linarith
  rw [sub_lt_zero, lt_div_iff₀ (by positivity)]
  linarith

theorem turing_large_k2_restores_stability {fu fv gu gv D1 D2 : ℝ}
    (hD1 : 0 < D1) (hD2 : 0 < D2) :
    ∃ K2 : ℝ, ∀ k2 : ℝ, K2 < k2 → 0 < dispersionDet fu fv gu gv D1 D2 k2 := by
  let B : ℝ := |D1 * gv + D2 * fu| / (D1 * D2) + |detJ fu fv gu gv| / (D1 * D2) + 1
  refine ⟨B, fun k2 hk => ?_⟩
  have hB_pos : 0 < B := by positivity
  have hk_pos : 0 < k2 := lt_trans hB_pos hk
  unfold dispersionDet
  have hid : (fu - D1 * k2) * (gv - D2 * k2) - fv * gu =
      D1 * D2 * k2 ^ 2 - (D1 * gv + D2 * fu) * k2 + detJ fu fv gu gv := by
    unfold detJ; ring
  rw [hid]
  have h1 : (D1 * gv + D2 * fu) * k2 ≤ |D1 * gv + D2 * fu| * k2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (le_of_lt hk_pos)
  have h2 : -detJ fu fv gu gv ≤ |detJ fu fv gu gv| := neg_le_abs _
  have h3 : |detJ fu fv gu gv| ≤ |detJ fu fv gu gv| * k2 := by
    have hk1 : 1 ≤ k2 := by
      have : 1 ≤ B := by dsimp [B]; linarith [show 0 ≤ |D1 * gv + D2 * fu| / (D1 * D2) + |detJ fu fv gu gv| / (D1 * D2) by positivity]
      linarith
    exact le_mul_of_one_le_right (abs_nonneg _) hk1
  have h4 : |D1 * gv + D2 * fu| + |detJ fu fv gu gv| < D1 * D2 * k2 := by
    have hD12 : 0 < D1 * D2 := mul_pos hD1 hD2
    have hlt : (|D1 * gv + D2 * fu| + |detJ fu fv gu gv|) / (D1 * D2) < k2 := by
      have hB_eq : (|D1 * gv + D2 * fu| + |detJ fu fv gu gv|) / (D1 * D2) + 1 = B := by
        dsimp [B]; ring
      linarith
    linarith [(div_lt_iff₀ hD12).mp hlt]
  nlinarith

theorem turing_cross_terms_opposite_sign {fu fv gu gv : ℝ}
    (hdet : 0 < detJ fu fv gu gv) (hfu : 0 < fu) (hgv : gv < 0) :
    fv * gu < 0 := by
  unfold detJ at hdet
  nlinarith

theorem turing_dispersion_quadratic_convex {fu fv gu gv D1 D2 k2 : ℝ}
    (hD1 : 0 < D1) (hD2 : 0 < D2) :
    dispersionDet fu fv gu gv D1 D2 (turingCriticalWavenumberSq fu fv gu gv D1 D2) ≤
    dispersionDet fu fv gu gv D1 D2 k2 := by
  rw [turing_min_det_value fu fv gu gv D1 D2 hD1 hD2]
  unfold dispersionDet detJ
  have hD12 : 0 < D1 * D2 := mul_pos hD1 hD2
  have hsq : 0 ≤ (D1 * D2 * k2 - (D1 * gv + D2 * fu) / 2) ^ 2 / (D1 * D2) := by positivity
  have hid : (fu - D1 * k2) * (gv - D2 * k2) - fv * gu -
      (fu * gv - fv * gu - (D1 * gv + D2 * fu) ^ 2 / (4 * D1 * D2)) =
      (D1 * D2 * k2 - (D1 * gv + D2 * fu) / 2) ^ 2 / (D1 * D2) := by
    have h1 : D1 ≠ 0 := ne_of_gt hD1
    have h2 : D2 ≠ 0 := ne_of_gt hD2
    field_simp [h1, h2]
    ring
  linarith

theorem turing_wavelength_inverse_k {kc : ℝ} (hk : 0 < kc) :
    0 < 2 * Real.pi / kc := by
  exact div_pos (by positivity [Real.pi_pos]) hk

theorem turing_lali_ratio_threshold_pos {fu gv fv gu : ℝ}
    (hdet : 0 < detJ fu fv gu gv) (hfu : 0 < fu) :
    0 < (detJ fu fv gu gv + Real.sqrt (detJ fu fv gu gv ^ 2 - fu * gv * detJ fu fv gu gv)) := by
  linarith [Real.sqrt_nonneg (detJ fu fv gu gv ^ 2 - fu * gv * detJ fu fv gu gv)]

theorem turing_symmetric_diffusion_scales_eigenvalue (fu fv gu gv D1 D2 k2 s : ℝ) (hs : 0 < s) :
    dispersionDet fu fv gu gv (s * D1) (s * D2) (k2 / s) = dispersionDet fu fv gu gv D1 D2 k2 := by
  unfold dispersionDet
  have hs0 : s ≠ 0 := ne_of_gt hs
  field_simp [hs0]

theorem turing_saddle_hom_trace_pos_forbidden {fu gv : ℝ} (htr : traceJ fu gv < 0) (hfu : 0 < fu) :
    gv < -fu := by
  unfold traceJ at htr
  linarith

theorem turing_instability_band_bounded {fu fv gu gv D1 D2 k2 : ℝ}
    (h : turingInstabilityConditions fu fv gu gv D1 D2)
    (hneg : dispersionDet fu fv gu gv D1 D2 k2 < 0) :
    0 < k2 := by
  rcases h with ⟨_, hdet, hD1, hD2, hpos, _⟩
  by_contra hk
  push_neg at hk
  unfold dispersionDet detJ at *
  have hid : (fu - D1 * k2) * (gv - D2 * k2) - fv * gu =
      (fu * gv - fv * gu) - (D1 * gv + D2 * fu) * k2 + D1 * D2 * k2 ^ 2 := by ring
  rw [hid] at hneg
  have h1 : 0 ≤ -(D1 * gv + D2 * fu) * k2 := mul_nonneg_of_nonpos_of_nonpos (by linarith) hk
  have h2 : 0 ≤ D1 * D2 * k2 ^ 2 := by positivity
  linarith

theorem turing_linear_growth_rate_pos_iff_det_neg {tr det : ℝ} (htr : tr < 0) :
    0 < (tr + Real.sqrt (tr ^ 2 - 4 * det)) / 2 ↔ det < 0 := by
  constructor
  · intro h
    have hlt : -tr < Real.sqrt (tr ^ 2 - 4 * det) := by linarith
    by_cases hnonneg : 0 ≤ tr ^ 2 - 4 * det
    · have hsq : (-tr) ^ 2 < Real.sqrt (tr ^ 2 - 4 * det) ^ 2 :=
        sq_lt_sq' (by linarith) hlt
      rw [Real.sq_sqrt hnonneg] at hsq
      linarith
    · exfalso
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnonneg)] at hlt
      linarith
  · intro hdet
    have hsq : (-tr) ^ 2 < tr ^ 2 - 4 * det := by nlinarith
    have hlt : -tr < Real.sqrt (tr ^ 2 - 4 * det) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ -tr)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith

end
end UHFT.TrackII
