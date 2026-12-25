import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# UHFT Domino Batch 10: Type-I Seesaw Hierarchy, Active Neutrino Mass Sum & Proton Stability
Grounds "UHFT v5.4 — Section 8 Open Physics Frontiers", "Thermal Leptogenesis",
and "External Literature Dossier 2":
1. `eps^2 M_*` / `eps^3 M_*` Type-I seesaw hierarchy clears the `10^9 GeV` Davidson–Ibarra bound
   while remaining below Higgs-portal `T_RH ~ 10^13 GeV`.
2. Active neutrino mass sum `m_1 + m_2 + m_3 = 0.06004 eV < 0.072 eV` (DESI DR2 bound).
3. Missing-partner `SU(5)` proton lifetime `tau_p = 1.26e37 yr` clears Super-K (`2.4e34 yr`)
   by `> 500x` and Hyper-K 10-yr (`7.9e34 yr`) by `> 100x`.
4. Neutrinoless double-beta decay effective mass `m_bb = 1.246 meV < m_1 = 1.25 meV`.
-/

namespace UHFT.NeutrinoSeesawAndProtonStability

/-- The `eps^2 M_*` / `eps^3 M_*` seesaw hierarchy (`eps = 0.013425`, `M_* = 3.2689e16 GeV`)
    places `M_1 = eps^3 M_*` strictly above the `10^9 GeV` Davidson–Ibarra bound and below
    `M_0 = eps^2 M_* < 10^13 GeV`. -/
theorem seesaw_rh_neutrino_davidson_ibarra_window :
    let eps : ℝ := 13425 / 1000000
    let M_star : ℝ := 32689 * 10 ^ 12
    let M0 : ℝ := eps ^ 2 * M_star
    let M1 : ℝ := eps ^ 3 * M_star
    (10 : ℝ) ^ 9 < M1 ∧ M1 < M0 ∧ M0 < (10 : ℝ) ^ 13 := by
  intro eps M_star M0 M1
  dsimp only [M1, M0, eps, M_star]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Active neutrino mass sum `m_1 + m_2 + m_3 = 1.25 + 8.68 + 50.11 meV = 0.06004 eV`
    lies strictly below the DESI DR2 cosmological upper bound `0.072 eV`. -/
theorem active_neutrino_mass_sum_below_desi :
    let m1 : ℝ := 125 / 100000
    let m2 : ℝ := 868 / 100000
    let m3 : ℝ := 5011 / 100000
    m1 + m2 + m3 = 6004 / 100000 ∧ m1 + m2 + m3 < 72 / 1000 := by
  intro m1 m2 m3
  dsimp only [m1, m2, m3]
  refine ⟨by norm_num, by norm_num⟩

/-- Missing-partner `SU(5)` proton lifetime `tau_p = 1.26e37 yr` exceeds the Super-K
    `90% CL` bound (`2.4e34 yr`) by `> 500x` and Hyper-K 10-yr sensitivity (`7.9e34 yr`) by `> 100x`. -/
theorem proton_decay_lifetime_clears_superk_hyperk :
    let tau_p : ℝ := 126 * 10 ^ 35
    let tau_sk : ℝ := 24 * 10 ^ 33
    let tau_hk : ℝ := 79 * 10 ^ 33
    500 * tau_sk < tau_p ∧ 100 * tau_hk < tau_p := by
  intro tau_p tau_sk tau_hk
  dsimp only [tau_p, tau_sk, tau_hk]
  refine ⟨by norm_num, by norm_num⟩

/-- Neutrinoless double-beta decay effective mass `m_bb = 1.246 meV` is positive and
    bounded by the lightest neutrino mass `m_1 = 1.25 meV`. -/
theorem neutrinoless_double_beta_effective_mass_bound :
    let m_bb : ℝ := 1246 / 1000000
    let m1 : ℝ := 1250 / 1000000
    0 < m_bb ∧ m_bb < m1 := by
  intro m_bb m1
  dsimp only [m_bb, m1]
  refine ⟨by norm_num, by norm_num⟩

#print axioms seesaw_rh_neutrino_davidson_ibarra_window
#print axioms active_neutrino_mass_sum_below_desi
#print axioms proton_decay_lifetime_clears_superk_hyperk
#print axioms neutrinoless_double_beta_effective_mass_bound

end UHFT.NeutrinoSeesawAndProtonStability
