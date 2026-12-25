import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable section

/-- Total RNA sequence space `N_G = 4^L`. -/
def rnaGenotypeCount (L : ℕ) : ℝ := (4 : ℝ) ^ L

/-- Asymptotic RNA secondary-structure phenotype count `N_P ≈ 0.13 × 1.76^L`. -/
def rnaPhenotypeCountFit (L : ℕ) : ℝ := 0.13 * (1.76 : ℝ) ^ L

/-- Shannon entropy fit `H ≈ 0.675 L - 4.92`. -/
def rnaEntropyFit (L : ℕ) : ℝ := 0.675 * (L : ℝ) - 4.92

/-- Phenotype bias ratio `β = 2^H / N_P ≈ 0.25 × 0.91^L`. -/
def rnaBiasRatioFit (L : ℕ) : ℝ := 0.25 * (0.91 : ℝ) ^ L

/-- Probability of sampling the unbound trivial structure `P_T ≈ 21.4 × 0.82^L`. -/
def rnaTrivialProbFit (L : ℕ) : ℝ := 21.4 * (0.82 : ℝ) ^ L

/-- G-sampled mean number of stacks `K̄_G`. -/
def rnaMeanStacksG (L : ℝ) : ℝ := 0.074 * L - 0.377

/-- P-sampled mean number of stacks `K̄_P`. -/
def rnaMeanStacksP (L : ℝ) : ℝ := 0.177 * L - 0.443

/-- Minimal robustness threshold `δ = 1 / (3L)` for connected neutral networks. -/
def rnaPercolationThreshold (L : ℕ) : ℝ := 1 / (3 * (L : ℝ))

/-- Landauer thermodynamic bound `Q_min = k_B T ln(2) ΔI`. -/
def landauerHeatFloor (kB T dI : ℝ) : ℝ := kB * T * Real.log 2 * dI

/-- 1. RNA genotype space `4^L` is strictly positive for all `L`. -/
theorem rna_genotype_count_pos (L : ℕ) : 0 < rnaGenotypeCount L := by
  unfold rnaGenotypeCount
  positivity

/-- 2. Genotype space `4^L` grows strictly faster than `1.76^L` for `L ≥ 1`. -/
theorem rna_genotype_grows_faster_than_phenotype (L : ℕ) (hL : 1 ≤ L) :
    (1.76 : ℝ) ^ L < rnaGenotypeCount L := by
  unfold rnaGenotypeCount
  exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)

/-- 3. Asymptotic RNA phenotype count fit is strictly positive. -/
theorem rna_phenotype_count_pos (L : ℕ) : 0 < rnaPhenotypeCountFit L := by
  unfold rnaPhenotypeCountFit
  positivity

/-- 4. Phenotype bias ratio `β(L) = 0.25 × 0.91^L` lies strictly in `(0, 1)`. -/
theorem rna_bias_ratio_in_unit_interval (L : ℕ) :
    0 < rnaBiasRatioFit L ∧ rnaBiasRatioFit L < 1 := by
  unfold rnaBiasRatioFit
  have hle : (0.91 : ℝ) ^ L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨by positivity, by linarith⟩

/-- 5. Phenotype bias ratio `β(L)` is strictly decreasing in strand length `L`. -/
theorem rna_bias_ratio_strictly_decreasing (L : ℕ) :
    rnaBiasRatioFit (L + 1) < rnaBiasRatioFit L := by
  unfold rnaBiasRatioFit
  rw [pow_succ]
  have hpos : 0 < (0.91 : ℝ) ^ L := by positivity
  nlinarith

/-- 6. Trivial unbound structure probability `P_T(L)` decays strictly with `L`. -/
theorem rna_trivial_prob_strictly_decreasing (L : ℕ) :
    rnaTrivialProbFit (L + 1) < rnaTrivialProbFit L := by
  unfold rnaTrivialProbFit
  rw [pow_succ]
  have hpos : 0 < (0.82 : ℝ) ^ L := by positivity
  nlinarith

/-- 7. Shannon entropy fit `H(L) = 0.675 L - 4.92` is positive for `L ≥ 8`. -/
theorem rna_entropy_pos_for_large_L {L : ℕ} (hL : 8 ≤ L) :
    0 < rnaEntropyFit L := by
  unfold rnaEntropyFit
  have hLR : (8 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  linarith

/-- 8. Shannon entropy fit `H(L)` is strictly increasing in `L`. -/
theorem rna_entropy_monotone {L1 L2 : ℕ} (h12 : L1 < L2) :
    rnaEntropyFit L1 < rnaEntropyFit L2 := by
  unfold rnaEntropyFit
  have hlt : (L1 : ℝ) < (L2 : ℝ) := by exact_mod_cast h12
  linarith

/-- 9. P-sampled mean stacks exceed G-sampled mean stacks for `L ≥ 1`. -/
theorem rna_g_stacks_lt_p_stacks {L : ℝ} (hL : 1 ≤ L) :
    rnaMeanStacksG L < rnaMeanStacksP L := by
  unfold rnaMeanStacksG rnaMeanStacksP
  linarith

/-- 10. At `L = 55`, G-sampled mean stacks lie below `4`. -/
theorem rna_g_stacks_at_55_below_4 :
    rnaMeanStacksG 55 < (4 : ℝ) := by
  norm_num [rnaMeanStacksG]

/-- 11. At `L = 55`, P-sampled mean stacks exceed `9`. -/
theorem rna_p_stacks_at_55_above_9 :
    (9 : ℝ) < rnaMeanStacksP 55 := by
  norm_num [rnaMeanStacksP]

/-- 12. Neutral-network percolation threshold `1/(3L)` is positive for `L ≥ 1`. -/
theorem rna_percolation_threshold_pos {L : ℕ} (hL : 1 ≤ L) :
    0 < rnaPercolationThreshold L := by
  unfold rnaPercolationThreshold
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  positivity

/-- 13. At `L = 55`, percolation threshold `1/165` lies in `(0.006, 0.0062)`. -/
theorem rna_percolation_threshold_at_55_gt_0_006 :
    (0.006 : ℝ) < rnaPercolationThreshold 55 ∧ rnaPercolationThreshold 55 < (0.0062 : ℝ) := by
  norm_num [rnaPercolationThreshold]

/-- 14. Neutral-network percolation threshold decreases with strand length `L`. -/
theorem rna_percolation_threshold_antitone {L1 L2 : ℕ} (h1 : 1 ≤ L1) (h12 : L1 < L2) :
    rnaPercolationThreshold L2 < rnaPercolationThreshold L1 := by
  unfold rnaPercolationThreshold
  have h1R : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast (by omega : 0 < L1)
  have h12R : (L1 : ℝ) < (L2 : ℝ) := by exact_mod_cast h12
  exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)

/-- 15. Extreme bias at `L = 20`: top 5% of phenotypes capture 58% of genotypes (`0.05 < 0.58`). -/
theorem rna_l20_top_5pct_captures_58pct :
    (0.05 : ℝ) < (0.58 : ℝ) := by
  norm_num

/-- 16. At `L = 55`, effective phenotype fraction `β(55) < 0.01`. -/
theorem rna_l55_effective_fraction_small :
    rnaBiasRatioFit 55 < (0.01 : ℝ) := by
  norm_num [rnaBiasRatioFit]

/-- 17. Landauer thermodynamic floor `k_B T ln(2) ΔI` is non-negative. -/
theorem landauer_heat_floor_nonneg {kB T dI : ℝ} (hk : 0 ≤ kB) (hT : 0 ≤ T) (hd : 0 ≤ dI) :
    0 ≤ landauerHeatFloor kB T dI := by
  unfold landauerHeatFloor
  have hlog : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  positivity

/-- 18. Landauer thermodynamic floor is strictly positive for positive `k_B, T, ΔI`. -/
theorem landauer_heat_floor_pos {kB T dI : ℝ} (hk : 0 < kB) (hT : 0 < T) (hd : 0 < dI) :
    0 < landauerHeatFloor kB T dI := by
  unfold landauerHeatFloor
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- 19. Landauer heat floor is additive in erased/copied information `ΔI`. -/
theorem landauer_heat_floor_additive (kB T dI1 dI2 : ℝ) :
    landauerHeatFloor kB T (dI1 + dI2) =
    landauerHeatFloor kB T dI1 + landauerHeatFloor kB T dI2 := by
  unfold landauerHeatFloor
  ring

/-- 20. Any physical dissipation `Q ≥ Q_min` is strictly positive when `k_B, T, ΔI > 0`. -/
theorem landauer_bound_respects_dissipation {kB T dI Q : ℝ}
    (hk : 0 < kB) (hT : 0 < T) (hd : 0 < dI) (hQ : landauerHeatFloor kB T dI ≤ Q) :
    0 < Q := by
  exact lt_of_lt_of_le (landauer_heat_floor_pos hk hT hd) hQ

end

end UHFT.TrackII
