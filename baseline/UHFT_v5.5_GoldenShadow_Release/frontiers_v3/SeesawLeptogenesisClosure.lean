import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# UHFT Track 2: Dimension-5 ε² M_* Seesaw, Thermal Leptogenesis & DESI DR2 Neutrino Sum
Grounds Section 8.1.2, Section 8.2.2, and the Thermal Leptogenesis synthesis:
1. Monotonic hierarchy `M_1 = eps^3 * M_* < M_0 = eps^2 * M_* < M_*` for `0 < eps < 1`.
2. Exact Type-I seesaw `1/eps` lift: `c_nu * (v_u^2 * eps) / (eps^2 * M_*) = c_nu * v_u^2 / (eps * M_*)`.
3. Lightest right-handed neutrino `M_1 = eps^3 * M_*` clears the Davidson–Ibarra `1e9 GeV`
   thermal leptogenesis threshold.
4. Active neutrino mass sum `m1 + m2 + m3 = 0.06004 eV < 0.072 eV` (DESI DR2 bound).
-/

namespace UHFT.SeesawLeptogenesisClosure

/-- Hierarchical flavon scale ordering `eps^3 * M_* < eps^2 * M_* < M_*` for `0 < eps < 1`
    and `0 < M_*`. -/
theorem seesaw_eps_hierarchy
    (eps M_star : ℝ) (he0 : 0 < eps) (he1 : eps < 1) (hM : 0 < M_star) :
    eps ^ 3 * M_star < eps ^ 2 * M_star ∧ eps ^ 2 * M_star < M_star := by
  have he2 : 0 < eps ^ 2 := sq_pos_of_pos he0
  have he2_lt : eps ^ 2 < 1 := by nlinarith
  refine ⟨?_, ?_⟩
  · have h32 : eps ^ 3 < eps ^ 2 := by
      have : eps ^ 3 = eps ^ 2 * eps := by ring
      rw [this]; nlinarith
    exact mul_lt_mul_of_pos_right h32 hM
  · nlinarith

/-- Exact Type-I seesaw `1/eps` lift when `D_{3h} × U(1)_{B-L}` forbids a bare Majorana mass
    and generates `M_0 = eps^2 * M_*` at dimension-5 while Dirac mass is `sqrt(eps) * v_u`. -/
theorem seesaw_dimension5_neutrino_lift
    (c_nu v_u eps M_star : ℝ) (he : eps ≠ 0) (hM : M_star ≠ 0) :
    c_nu * (v_u ^ 2 * eps) / (eps ^ 2 * M_star) =
      c_nu * v_u ^ 2 / (eps * M_star) := by
  field_simp [he, hM]

/-- At canonical UHFT v5.4 values `eps = 0.013425`, `M_Pl = 2.435e18 GeV`, `M_* = M_Pl * eps`,
    the lightest right-handed neutrino mass `M_1 = eps^3 * M_*` exceeds `1e9 GeV`
    (Davidson–Ibarra thermal leptogenesis bound) and sits below `1e11 GeV`. -/
theorem davidson_ibarra_leptogenesis_window
    (eps M_Pl M_star M_1 : ℝ)
    (heps : eps = 0.013425)
    (hPl : M_Pl = 2.435e18)
    (hMs : M_star = M_Pl * eps)
    (hM1 : M_1 = eps ^ 3 * M_star) :
    1e9 < M_1 ∧ M_1 < 1e11 := by
  rw [hM1, hMs, heps, hPl]
  refine ⟨by norm_num, by norm_num⟩

/-- Cosmological active neutrino mass sum `m1 + m2 + m3 = 0.06004 eV < 0.072 eV`
    respecting the DESI DR2 upper bound. -/
theorem active_neutrino_mass_sum_desi_bound
    (m1 m2 m3 : ℝ)
    (hm1 : m1 = 0.00125) (hm2 : m2 = 0.00868) (hm3 : m3 = 0.05011) :
    m1 + m2 + m3 = 0.06004 ∧ m1 + m2 + m3 < 0.072 := by
  rw [hm1, hm2, hm3]
  refine ⟨by norm_num, by norm_num⟩

#print axioms seesaw_eps_hierarchy
#print axioms seesaw_dimension5_neutrino_lift
#print axioms davidson_ibarra_leptogenesis_window
#print axioms active_neutrino_mass_sum_desi_bound

end UHFT.SeesawLeptogenesisClosure
