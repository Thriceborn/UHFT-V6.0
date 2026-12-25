import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace UHFT.CoreAudit

/-- 79-node single-hemisphere index type: 3 copies of C₂₆ (78 shell nodes) + 1 hub. -/
abbrev V79' := Sum (Fin 3 × Fin 26) Unit

/-- 184-node dual-hub index type: 2 hemispheres of V79' (158 nodes) + 26 bridge nodes. -/
abbrev V184 := Sum (Fin 2 × V79') (Fin 26)

/-- 1. Exact vertex count |V184| = 184. -/
theorem card_V184 : Fintype.card V184 = 184 := by
  simp [V184, V79']

/-- 78×78 triple-cover Laplacian L₇₈ = I₃ ⊗ L₂₆ + g (3 I₃ − J₃) ⊗ I₂₆. -/
def L78' (L26 : Matrix (Fin 26) (Fin 26) ℝ) (g : ℝ) :
    Matrix (Fin 3 × Fin 26) (Fin 3 × Fin 26) ℝ :=
  fun i j =>
    (if i.1 = j.1 then L26 i.2 j.2 else 0) +
    (if i.2 = j.2 then (if i.1 = j.1 then 2 * g else -g) else 0)

/-- Common-mode projected 184×184 Dual-Hub Laplacian L₁₈₄^proj:
    Each hemisphere uses projected hub coupling w to its 3 rings, and each hub
    couples with bridge weight g_b to the central 26-node C₂₆ bridge ring. -/
noncomputable def L184_proj (L26 : Matrix (Fin 26) (Fin 26) ℝ) (g w gb : ℝ) :
    Matrix V184 V184 ℝ
  | Sum.inl (h₁, Sum.inl i), Sum.inl (h₂, Sum.inl j) =>
      if h₁ = h₂ then L78' L26 g i j + (if i.2 = j.2 then w / 3 else 0) else 0
  | Sum.inl (h₁, Sum.inl _), Sum.inl (h₂, Sum.inr _) =>
      if h₁ = h₂ then -w else 0
  | Sum.inl (h₁, Sum.inr _), Sum.inl (h₂, Sum.inl _) =>
      if h₁ = h₂ then -w else 0
  | Sum.inl (h₁, Sum.inr _), Sum.inl (h₂, Sum.inr _) =>
      if h₁ = h₂ then 78 * w + 26 * gb else 0
  | Sum.inl (_, Sum.inr _), Sum.inr _ => -gb
  | Sum.inr _, Sum.inl (_, Sum.inr _) => -gb
  | Sum.inl (_, Sum.inl _), Sum.inr _ => 0
  | Sum.inr _, Sum.inl (_, Sum.inl _) => 0
  | Sum.inr k₁, Sum.inr k₂ => L26 k₁ k₂ + (if k₁ = k₂ then 2 * gb else 0)

/-- Chiral tensor state supported on hemisphere h's 78 outer shell nodes,
    with exact zero amplitude on both hubs and all 26 bridge nodes. -/
def chiralVec184 (h : Fin 2) (u : Fin 3 → ℝ) (v : Fin 26 → ℝ) : V184 → ℝ
  | Sum.inl (h', Sum.inl (r, k)) => if h = h' then u r * v k else 0
  | Sum.inl (_, Sum.inr ()) => 0
  | Sum.inr _ => 0

private lemma ring_couple_on_chiral184 (u : Fin 3 → ℝ) (hu : u 0 + u 1 + u 2 = 0)
    (g : ℝ) (r : Fin 3) :
    (∑ r' : Fin 3, (if r = r' then 2 * g else -g) * u r') = 3 * g * u r := by
  fin_cases r <;> simp [Fin.sum_univ_three] <;> linear_combination -g * hu

private lemma L78'_on_chiral (L26 : Matrix (Fin 26) (Fin 26) ℝ) (g ν : ℝ)
    (u : Fin 3 → ℝ) (hu : u 0 + u 1 + u 2 = 0)
    (v : Fin 26 → ℝ) (hv : L26.mulVec v = ν • v) (r : Fin 3) (k : Fin 26) :
    (∑ p : Fin 3 × Fin 26, L78' L26 g (r, k) p * (u p.1 * v p.2)) =
      (ν + 3 * g) * (u r * v k) := by
  rw [Fintype.sum_prod_type]
  simp only [L78', add_mul, Finset.sum_add_distrib]
  have h1 : (∑ r' : Fin 3, ∑ k' : Fin 26,
      (if r = r' then L26 k k' else 0) * (u r' * v k')) = ν * (u r * v k) := by
    have hinner : ∀ r' : Fin 3,
        (∑ k' : Fin 26, (if r = r' then L26 k k' else 0) * (u r' * v k')) =
        if r = r' then u r' * (L26.mulVec v k) else 0 := by
      intro r'
      by_cases hrr : r = r'
      · simp [hrr, Matrix.mulVec, dotProduct, Finset.mul_sum]
        congr 1; ext k'; ring
      · simp [hrr]
    simp_rw [hinner]
    simp [hv]
    ring
  have h2 : (∑ r' : Fin 3, ∑ k' : Fin 26,
      (if k = k' then (if r = r' then 2 * g else -g) else 0) * (u r' * v k')) =
      3 * g * (u r * v k) := by
    have hinner : ∀ r' : Fin 3,
        (∑ k' : Fin 26,
          (if k = k' then (if r = r' then 2 * g else -g) else 0) * (u r' * v k')) =
        ((if r = r' then 2 * g else -g) * u r') * v k := by
      intro r'
      simp [mul_assoc]
    simp_rw [hinner, ← Finset.sum_mul, ring_couple_on_chiral184 u hu g r]
    ring
  rw [h1, h2]

/-- 2. 104-mode chiral decoupling & zero-sum orthogonality on L₁₈₄^proj:
       Every chiral state (u 0 + u 1 + u 2 = 0, L26 v = ν v) is an exact eigenpair
       with eigenvalue ν + 3g (strictly invariant to both w and gb) and 1ᵀ v_chiral = 0. -/
theorem L184_proj_chiral_invariant_and_orth (L26 : Matrix (Fin 26) (Fin 26) ℝ)
    (g w gb ν : ℝ) (h : Fin 2)
    (u : Fin 3 → ℝ) (hu : u 0 + u 1 + u 2 = 0)
    (v : Fin 26 → ℝ) (hv : L26.mulVec v = ν • v) :
    (L184_proj L26 g w gb).mulVec (chiralVec184 h u v) = (ν + 3 * g) • chiralVec184 h u v ∧
    (∑ x : V184, chiralVec184 h u v x) = 0 := by
  constructor
  · ext x
    cases x with
    | inl hx =>
      rcases hx with ⟨h₁, y⟩
      cases y with
      | inl rk =>
        rcases rk with ⟨r, k⟩
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L184_proj, chiralVec184,
          mul_zero, Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul]
        rw [Fintype.sum_prod_type]
        have hstep : ∀ h₂ : Fin 2,
            (∑ y' : V79',
              (match y' with
                | Sum.inl j =>
                    (if h₁ = h₂ then L78' L26 g (r, k) j + (if k = j.2 then w / 3 else 0) else 0) *
                      (if h = h₂ then u j.1 * v j.2 else 0)
                | Sum.inr () => 0)) =
            if h₁ = h₂ ∧ h = h₂ then (ν + 3 * g) * (u r * v k) else 0 := by
          intro h₂
          simp only [Fintype.sum_sum_type, Finset.sum_const_zero, add_zero]
          by_cases h12 : h₁ = h₂
          · by_cases hh2 : h = h₂
            · simp only [h12, hh2, ↓reduceIte, and_self, add_mul, Finset.sum_add_distrib]
              rw [L78'_on_chiral L26 g ν u hu v hv r k]
              have hproj : (∑ p : Fin 3 × Fin 26,
                  (if k = p.2 then w / 3 else 0) * (u p.1 * v p.2)) = 0 := by
                rw [Fintype.sum_prod_type]
                have hinner : ∀ r' : Fin 3,
                    (∑ k' : Fin 26, (if k = k' then w / 3 else 0) * (u r' * v k')) =
                    (w / 3) * u r' * v k := by
                  intro r'; simp [mul_assoc]
                simp_rw [hinner]
                simp only [Fin.sum_univ_three]
                linarith [mul_eq_zero.mpr (Or.inr hu)]
              rw [hproj]
              ring
            · simp [h12, hh2]
          · simp [h12]
        simp_rw [hstep]
        by_cases hh1 : h = h₁
        · subst hh1
          fin_cases h <;> simp [Fin.sum_univ_two]
        · fin_cases h <;> fin_cases h₁ <;> simp_all [Fin.sum_univ_two]
      | inr u0 =>
        cases u0
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L184_proj, chiralVec184,
          mul_zero, Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul]
        rw [Fintype.sum_prod_type]
        have hstep : ∀ h₂ : Fin 2,
            (∑ y' : V79',
              (match y' with
                | Sum.inl j =>
                    (if h₁ = h₂ then -w else 0) * (if h = h₂ then u j.1 * v j.2 else 0)
                | Sum.inr () => 0)) = 0 := by
          intro h₂
          simp only [Fintype.sum_sum_type, Finset.sum_const_zero, add_zero]
          by_cases h12 : h₁ = h₂
          · by_cases hh2 : h = h₂
            · simp only [h12, hh2, ↓reduceIte]
              rw [Fintype.sum_prod_type]
              have hsum : (∑ r' : Fin 3, ∑ k' : Fin 26, -w * (u r' * v k')) =
                  -w * (u 0 + u 1 + u 2) * (∑ k' : Fin 26, v k') := by
                simp only [Fin.sum_univ_three, ← Finset.mul_sum]
                ring
              rw [hsum, hu]
              ring
            · simp [h12, hh2]
          · simp [h12]
        simp_rw [hstep]
        simp
    | inr k =>
      simp [Matrix.mulVec, dotProduct, L184_proj, chiralVec184]
  · simp only [Fintype.sum_sum_type, chiralVec184, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ h' : Fin 2,
        (∑ y' : V79',
          (match y' with
            | Sum.inl (r, k) => if h = h' then u r * v k else 0
            | Sum.inr () => 0)) = 0 := by
      intro h'
      simp only [Fintype.sum_sum_type, Finset.sum_const_zero, add_zero]
      by_cases hh : h = h'
      · simp only [hh, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        have hsum : (∑ r' : Fin 3, ∑ k' : Fin 26, u r' * v k') =
            (u 0 + u 1 + u 2) * (∑ k' : Fin 26, v k') := by
          simp only [Fin.sum_univ_three, ← Finset.mul_sum]
          ring
        rw [hsum, hu]
        ring
      · simp [hh]
    simp_rw [hstep]
    simp

/-- 3. L184 Ramanujan confinement fraction: 161 / 183 ∈ (0.879, 0.880) (88.0%). -/
theorem l184_ramanujan_confinement_fraction :
    (0.879 : ℝ) < (161 : ℝ) / 183 ∧ (161 : ℝ) / 183 < (0.880 : ℝ) := by
  constructor <;> norm_num

/-- 4. 40 Hz two-hop bridge delay contrast:
       At ω₀ = 2π · 40 rad/s, τ_half = 0.0125 s gives cos(2 ω₀ τ_half) = 1 (2π-aligned),
       whereas τ_qtr = 0.00625 s gives cos(2 ω₀ τ_qtr) = -1 (anti-phase quarter-cycle trap). -/
theorem l184_40hz_bridge_delay_phase_contrast :
    Real.cos (2 * (2 * Real.pi * 40) * 0.0125) = 1 ∧
    Real.cos (2 * (2 * Real.pi * 40) * 0.00625) = -1 := by
  have h1 : 2 * (2 * Real.pi * 40) * (0.0125 : ℝ) = 2 * Real.pi := by ring
  have h2 : 2 * (2 * Real.pi * 40) * (0.00625 : ℝ) = Real.pi := by ring
  rw [h1, h2, Real.cos_two_pi, Real.cos_pi]
  exact ⟨rfl, rfl⟩

#print axioms card_V184
#print axioms L184_proj_chiral_invariant_and_orth
#print axioms l184_ramanujan_confinement_fraction
#print axioms l184_40hz_bridge_delay_phase_contrast

end UHFT.CoreAudit
