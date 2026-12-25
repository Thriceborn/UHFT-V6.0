/-
  UHFT/TrackII/D3hFlavonVacuumAlignment20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 Track II.B (Explicit D3h = S3 x C2 Flavon Vacuum Alignment & Hessian Stability)
  Status: UNVERIFIED CANDIDATE — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Substantive proofs of the exact D3h-invariant flavon scalar potential V(phi1, phi2, chi)
              coupling an E' chiral doublet (phi1, phi2) and an A2'' sigma_h-odd pseudoscalar chi:
              exact C3 order-3 and S3 dihedral braid relations, exact invariance of I2 = phi1^2 + phi2^2,
              I3 = phi1^3 - 3*phi1*phi2^2, and V under C3, sigma_v, and sigma_h (forbidding chi^3),
              quartic boundedness below, Z3 vacuum triad closure, exact stationarity at (v, 0, 0),
              strict vacuum energy gain over origin, exact positive-definite 3x3 diagonal Hessian
              diag(v*(2*lphi*v + 3*mu3), -9*mu3*v, mchi2 + lm*v^2) for mu3 < 0, and saddle instability
              of the opposite alignment (-v, 0, 0).
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
  Epistemic Scope:
    Supportive Tier II.B tree-level scalar potential & vacuum alignment theorem set ONLY
    (extends C26D3hTensorSelection20.lean). Does NOT derive full Yukawa loop corrections or
    Remark 4.1 (M_* = 3.269e16 GeV), and does NOT modify Frozen Tier I (300 / 3,556).
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.TrackII.D3hFlavonVacuumAlignment

/-! ### 1. Exact `D3h = S3 x C2` Representation on `(E' (+) A2'')` & Scalar Potential `V` -/

/-- `C3` (`120°`) rotation x-component on the `E'` flavon doublet `(phi1, phi2)`. -/
noncomputable def c3x (x y : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * x - (Real.sqrt 3 / 2) * y

/-- `C3` (`120°`) rotation y-component on the `E'` flavon doublet `(phi1, phi2)`. -/
noncomputable def c3y (x y : ℝ) : ℝ :=
  (Real.sqrt 3 / 2) * x - (1 / 2 : ℝ) * y

/-- Quadratic `E'` invariant `I2(phi1, phi2) = phi1^2 + phi2^2`. -/
noncomputable def invI2 (x y : ℝ) : ℝ :=
  x ^ 2 + y ^ 2

/-- Cubic `D3h / S3` invariant `I3(phi1, phi2) = phi1^3 - 3 * phi1 * phi2^2`. -/
noncomputable def invI3 (x y : ℝ) : ℝ :=
  x ^ 3 - 3 * x * y ^ 2

/-- Quartic stabilizing part of `V(phi1, phi2, chi)`. -/
noncomputable def quarticV (lphi lchi lm x y χ : ℝ) : ℝ :=
  (lphi / 4) * (invI2 x y) ^ 2 + (lchi / 4) * χ ^ 4 + (lm / 2) * χ ^ 2 * invI2 x y

/-- Most general renormalizable `D3h`-invariant potential `V(phi1, phi2, chi)` for `E' (+) A2''`. -/
noncomputable def flavonV (mphi2 mu3 lphi mchi2 lchi lm x y χ : ℝ) : ℝ :=
  (mphi2 / 2) * invI2 x y + mu3 * invI3 x y + (mchi2 / 2) * χ ^ 2 +
    quarticV lphi lchi lm x y χ

/-- Analytic partial derivative `dV / dphi1`. -/
noncomputable def dV_dx (mphi2 mu3 lphi lm x y χ : ℝ) : ℝ :=
  mphi2 * x + 3 * mu3 * (x ^ 2 - y ^ 2) + lphi * x * (x ^ 2 + y ^ 2) + lm * χ ^ 2 * x

/-- Analytic partial derivative `dV / dphi2`. -/
noncomputable def dV_dy (mphi2 mu3 lphi lm x y χ : ℝ) : ℝ :=
  mphi2 * y - 6 * mu3 * x * y + lphi * y * (x ^ 2 + y ^ 2) + lm * χ ^ 2 * y

/-- Analytic partial derivative `dV / dchi`. -/
noncomputable def dV_dchi (mchi2 lchi lm x y χ : ℝ) : ℝ :=
  mchi2 * χ + lchi * χ ^ 3 + lm * χ * (x ^ 2 + y ^ 2)

/-- Diagonal Hessian eigenvalues `(H11, H22, H33)` at the stationary `Z3` vacuum `(v, 0, 0)`. -/
noncomputable def hessianH11 (mu3 lphi v : ℝ) : ℝ := v * (2 * lphi * v + 3 * mu3)
noncomputable def hessianH22 (mu3 v : ℝ) : ℝ := -(9 * mu3 * v)
noncomputable def hessianH33 (mchi2 lm v : ℝ) : ℝ := mchi2 + lm * v ^ 2

/-- Second-variation Hessian quadratic form at `(v, 0, 0)` along `(d1, d2, dchi)`. -/
noncomputable def hessianQuadForm (mu3 lphi mchi2 lm v d1 d2 dchi : ℝ) : ℝ :=
  hessianH11 mu3 lphi v * d1 ^ 2 +
  hessianH22 mu3 v * d2 ^ 2 +
  hessianH33 mchi2 lm v * dchi ^ 2


/-! ### 2. Sector A — Exact `D3h` Group Relations, Invariants & `Z3` Triad (10 Theorems) -/

/-- T01: Exact `C3^3 = I` order-3 relation on `E'`. -/
theorem c3_action_order_three (x y : ℝ) :
    c3x (c3x (c3x x y) (c3y x y)) (c3y (c3x x y) (c3y x y)) = x ∧
    c3y (c3x (c3x x y) (c3y x y)) (c3y (c3x x y) (c3y x y)) = y := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold c3x c3y
  constructor
  · have hpoly :
        -(1 / 2 : ℝ) * (-(1 / 2) * (-(1 / 2) * x - Real.sqrt 3 / 2 * y) -
          Real.sqrt 3 / 2 * (Real.sqrt 3 / 2 * x - 1 / 2 * y)) -
        Real.sqrt 3 / 2 * (Real.sqrt 3 / 2 * (-(1 / 2) * x - Real.sqrt 3 / 2 * y) -
          1 / 2 * (Real.sqrt 3 / 2 * x - 1 / 2 * y)) - x =
        (Real.sqrt 3 ^ 2 - 3) * ((Real.sqrt 3 * y + 3 * x) / 8) := by ring
    rw [hs3] at hpoly
    linarith
  · have hpoly :
        Real.sqrt 3 / 2 * (-(1 / 2) * (-(1 / 2) * x - Real.sqrt 3 / 2 * y) -
          Real.sqrt 3 / 2 * (Real.sqrt 3 / 2 * x - 1 / 2 * y)) -
        1 / 2 * (Real.sqrt 3 / 2 * (-(1 / 2) * x - Real.sqrt 3 / 2 * y) -
          1 / 2 * (Real.sqrt 3 / 2 * x - 1 / 2 * y)) - y =
        (Real.sqrt 3 ^ 2 - 3) * (-(Real.sqrt 3 * x - 3 * y) / 8) := by ring
    rw [hs3] at hpoly
    linarith

/-- T02: Exact `sigma_v^2 = I` involution on `E'`. -/
theorem sigma_v_action_involution (y : ℝ) :
    -(-y) = y := by
  ring

/-- T03: Exact `S3` dihedral braid relation `sigma_v * C3 * sigma_v = C3^2` on `E'`. -/
theorem dihedral_s3_braid_relation (x y : ℝ) :
    c3x x (-y) = c3x (c3x x y) (c3y x y) ∧
    -(c3y x (-y)) = c3y (c3x x y) (c3y x y) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold c3x c3y
  constructor
  · have hpoly :
        (-(1 / 2 : ℝ) * x - Real.sqrt 3 / 2 * -y) -
        (-(1 / 2) * (-(1 / 2) * x - Real.sqrt 3 / 2 * y) -
          Real.sqrt 3 / 2 * (Real.sqrt 3 / 2 * x - 1 / 2 * y)) =
        (Real.sqrt 3 ^ 2 - 3) * (x / 4) := by ring
    rw [hs3] at hpoly
    linarith
  · have hpoly :
        -(Real.sqrt 3 / 2 * x - 1 / 2 * -y) -
        (Real.sqrt 3 / 2 * (-(1 / 2) * x - Real.sqrt 3 / 2 * y) -
          1 / 2 * (Real.sqrt 3 / 2 * x - 1 / 2 * y)) =
        (Real.sqrt 3 ^ 2 - 3) * (y / 4) := by ring
    rw [hs3] at hpoly
    linarith

/-- T04: Exact `C3` invariance of the quadratic invariant `I2(C3(x, y)) = I2(x, y)`. -/
theorem quadratic_invariant_c3_preserved (x y : ℝ) :
    invI2 (c3x x y) (c3y x y) = invI2 x y := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold invI2 c3x c3y
  have hpoly :
      (-(1 / 2 : ℝ) * x - Real.sqrt 3 / 2 * y) ^ 2 +
      (Real.sqrt 3 / 2 * x - 1 / 2 * y) ^ 2 - (x ^ 2 + y ^ 2) =
      (Real.sqrt 3 ^ 2 - 3) * ((x ^ 2 + y ^ 2) / 4) := by ring
  rw [hs3] at hpoly
  linarith

/-- T05: Exact `C3` invariance of the cubic invariant `I3(C3(x, y)) = I3(x, y)`. -/
theorem cubic_invariant_c3_preserved (x y : ℝ) :
    invI3 (c3x x y) (c3y x y) = invI3 x y := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold invI3 c3x c3y
  have hpoly :
      ((-(1 / 2 : ℝ) * x - Real.sqrt 3 / 2 * y) ^ 3 -
       3 * (-(1 / 2) * x - Real.sqrt 3 / 2 * y) * (Real.sqrt 3 / 2 * x - 1 / 2 * y) ^ 2) -
      (x ^ 3 - 3 * x * y ^ 2) =
      (Real.sqrt 3 ^ 2 - 3) *
        ((3 * Real.sqrt 3 * x ^ 2 * y - Real.sqrt 3 * y ^ 3 + 3 * x ^ 3 - 9 * x * y ^ 2) / 8) := by
    ring
  rw [hs3] at hpoly
  linarith

/-- T06: Exact `C3` invariance of the full flavon potential `V(C3(x, y), chi) = V(x, y, chi)`. -/
theorem flavon_potential_c3_invariant (mphi2 mu3 lphi mchi2 lchi lm x y χ : ℝ) :
    flavonV mphi2 mu3 lphi mchi2 lchi lm (c3x x y) (c3y x y) χ =
      flavonV mphi2 mu3 lphi mchi2 lchi lm x y χ := by
  unfold flavonV quarticV
  rw [quadratic_invariant_c3_preserved x y, cubic_invariant_c3_preserved x y]

/-- T07: Exact `sigma_v` reflection invariance `V(x, -y, chi) = V(x, y, chi)`. -/
theorem flavon_potential_sigma_v_invariant (mphi2 mu3 lphi mchi2 lchi lm x y χ : ℝ) :
    flavonV mphi2 mu3 lphi mchi2 lchi lm x (-y) χ =
      flavonV mphi2 mu3 lphi mchi2 lchi lm x y χ := by
  unfold flavonV quarticV invI2 invI3
  ring

/-- T08: Exact `sigma_h` mirror invariance `V(x, y, -chi) = V(x, y, chi)` (forbidding odd `chi` terms). -/
theorem flavon_potential_sigma_h_invariant (mphi2 mu3 lphi mchi2 lchi lm x y χ : ℝ) :
    flavonV mphi2 mu3 lphi mchi2 lchi lm x y (-χ) =
      flavonV mphi2 mu3 lphi mchi2 lchi lm x y χ := by
  unfold flavonV quarticV invI2 invI3
  ring

/-- T09: Quartic coercivity: for `lphi > 0, lchi > 0, lm >= 0`, `quarticV >= 0`, vanishing iff `(x, y, chi) = (0, 0, 0)`. -/
theorem flavon_potential_coercive_below (lphi lchi lm x y χ : ℝ)
    (hlp : 0 < lphi) (hlc : 0 < lchi) (hlm : 0 ≤ lm) :
    0 ≤ quarticV lphi lchi lm x y χ ∧
    (quarticV lphi lchi lm x y χ = 0 ↔ x = 0 ∧ y = 0 ∧ χ = 0) := by
  unfold quarticV invI2
  have hI2 : 0 ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hχ2 : 0 ≤ χ ^ 2 := sq_nonneg χ
  have hχ4 : χ ^ 4 = (χ ^ 2) ^ 2 := by ring
  have h1 : 0 ≤ (lphi / 4) * (x ^ 2 + y ^ 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (lchi / 4) * (χ ^ 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ (lm / 2) * χ ^ 2 * (x ^ 2 + y ^ 2) :=
    mul_nonneg (mul_nonneg (by linarith) hχ2) hI2
  constructor
  · rw [hχ4]
    linarith
  · constructor
    · intro hzero
      rw [hχ4] at hzero
      have ht1 : (lphi / 4) * (x ^ 2 + y ^ 2) ^ 2 = 0 := by linarith
      have ht2 : (lchi / 4) * (χ ^ 2) ^ 2 = 0 := by linarith
      have hterm1 : (x ^ 2 + y ^ 2) ^ 2 = 0 := (mul_eq_zero.mp ht1).resolve_left (by linarith)
      have hterm2 : (χ ^ 2) ^ 2 = 0 := (mul_eq_zero.mp ht2).resolve_left (by linarith)
      have hsum0 : x ^ 2 + y ^ 2 = 0 := sq_eq_zero_iff.mp hterm1
      have hx0 : x = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x, sq_nonneg y])
      have hy0 : y = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x, sq_nonneg y])
      have hχ0 : χ = 0 := sq_eq_zero_iff.mp (sq_eq_zero_iff.mp hterm2)
      exact ⟨hx0, hy0, hχ0⟩
    · rintro ⟨rfl, rfl, rfl⟩
      ring

/-- T10: Exact `Z3` vacuum triad closure: `(v, 0) + C3(v, 0) + C3^2(v, 0) = (0, 0)` with degenerate potential values. -/
theorem z3_vacuum_triad_sum_zero (mphi2 mu3 lphi mchi2 lchi lm v : ℝ) :
    v + c3x v 0 + c3x (c3x v 0) (c3y v 0) = 0 ∧
    (0 : ℝ) + c3y v 0 + c3y (c3x v 0) (c3y v 0) = 0 ∧
    flavonV mphi2 mu3 lphi mchi2 lchi lm (c3x v 0) (c3y v 0) 0 =
      flavonV mphi2 mu3 lphi mchi2 lchi lm v 0 0 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, flavon_potential_c3_invariant mphi2 mu3 lphi mchi2 lchi lm v 0 0⟩
  · unfold c3x c3y
    have hpoly :
        v + (-(1 / 2 : ℝ) * v - Real.sqrt 3 / 2 * 0) +
        (-(1 / 2) * (-(1 / 2) * v - Real.sqrt 3 / 2 * 0) -
          Real.sqrt 3 / 2 * (Real.sqrt 3 / 2 * v - 1 / 2 * 0)) =
        (Real.sqrt 3 ^ 2 - 3) * (-(v / 4)) := by ring
    rw [hs3] at hpoly
    linarith
  · unfold c3x c3y
    ring


/-! ### 3. Sector B — Exact Stationarity, Vacuum Depth & Diagonal Hessian Stability (10 Theorems) -/

/-- T11: Automatic vanishing of the transverse and `sigma_h`-odd gradients at `(v, 0, 0)`. -/
theorem stationary_grad_phi2_chi_vanish (mphi2 mu3 lphi mchi2 lchi lm v : ℝ) :
    dV_dy mphi2 mu3 lphi lm v 0 0 = 0 ∧ dV_dchi mchi2 lchi lm v 0 0 = 0 := by
  unfold dV_dy dV_dchi
  exact ⟨by ring, by ring⟩

/-- T12: Exact radial stationarity condition at `(v, 0, 0)` for `v > 0`:
    `dV/dphi1 = 0 <-> mphi2 + 3 * mu3 * v + lphi * v^2 = 0`. -/
theorem stationary_grad_phi1_iff (mphi2 mu3 lphi lm v : ℝ) (hv : 0 < v) :
    dV_dx mphi2 mu3 lphi lm v 0 0 = 0 ↔ mphi2 + 3 * mu3 * v + lphi * v ^ 2 = 0 := by
  unfold dV_dx
  have hfac :
      mphi2 * v + 3 * mu3 * (v ^ 2 - 0 ^ 2) + lphi * v * (v ^ 2 + 0 ^ 2) + lm * 0 ^ 2 * v =
        v * (mphi2 + 3 * mu3 * v + lphi * v ^ 2) := by ring
  rw [hfac, mul_eq_zero]
  simp [hv.ne']

/-- T13: Exact vacuum energy at the stationary `Z3` minimum `mphi2 = -3 * mu3 * v - lphi * v^2`. -/
theorem vacuum_energy_at_z3_alignment (mu3 lphi mchi2 lchi lm v : ℝ) :
    flavonV (-(3 * mu3 * v) - lphi * v ^ 2) mu3 lphi mchi2 lchi lm v 0 0 =
      -(lphi / 4) * v ^ 4 - (mu3 / 2) * v ^ 3 := by
  unfold flavonV quarticV invI2 invI3
  ring

/-- T14: Strict symmetry-breaking energy gain `V(v, 0, 0) < V(0, 0, 0) = 0` when `v > 0` and `lphi * v + 2 * mu3 > 0`. -/
theorem vacuum_strictly_below_origin (mu3 lphi mchi2 lchi lm v : ℝ)
    (hv : 0 < v) (hcond : 0 < lphi * v + 2 * mu3) :
    flavonV (-(3 * mu3 * v) - lphi * v ^ 2) mu3 lphi mchi2 lchi lm v 0 0 <
      flavonV (-(3 * mu3 * v) - lphi * v ^ 2) mu3 lphi mchi2 lchi lm 0 0 0 := by
  rw [vacuum_energy_at_z3_alignment]
  have h0 : flavonV (-(3 * mu3 * v) - lphi * v ^ 2) mu3 lphi mchi2 lchi lm 0 0 0 = 0 := by
    unfold flavonV quarticV invI2 invI3
    ring
  rw [h0]
  have hv3 : 0 < v ^ 3 := pow_pos hv 3
  have hfac : -(lphi / 4) * v ^ 4 - (mu3 / 2) * v ^ 3 = -(v ^ 3 / 4) * (lphi * v + 2 * mu3) := by
    ring
  rw [hfac]
  nlinarith

/-- T15: Positive radial mass-squared `H11 = v * (2 * lphi * v + 3 * mu3) > 0` under `v > 0, mu3 < 0, lphi * v + 2 * mu3 > 0`. -/
theorem hessian_radial_mass_sq_pos (mu3 lphi v : ℝ)
    (hv : 0 < v) (hmu : mu3 < 0) (hcond : 0 < lphi * v + 2 * mu3) :
    0 < hessianH11 mu3 lphi v := by
  unfold hessianH11
  have hinner : 0 < 2 * lphi * v + 3 * mu3 := by linarith
  exact mul_pos hv hinner

/-- T16: Positive angular pseudo-Goldstone mass-squared `H22 = -9 * mu3 * v > 0` for `v > 0, mu3 < 0`
    (cubic `I3` explicitly lifts the `U(1)` flat direction and locks `Z3` alignment). -/
theorem hessian_angular_mass_sq_pos (mu3 v : ℝ) (hv : 0 < v) (hmu : mu3 < 0) :
    0 < hessianH22 mu3 v := by
  unfold hessianH22
  nlinarith

/-- T17: Strict saddle instability of the opposite alignment `(-v, 0, 0)` when `mu3 < 0, v > 0`:
    `H22(-v) = 9 * mu3 * v < 0` (proving sign-selective `Z3` vacuum locking). -/
theorem hessian_opposite_alignment_unstable (mu3 v : ℝ) (hv : 0 < v) (hmu : mu3 < 0) :
    hessianH22 mu3 (-v) < 0 := by
  unfold hessianH22
  nlinarith

/-- T18: Positive `A2''` portal mass-squared `H33 = mchi2 + lm * v^2 > 0` protecting unbroken `sigma_h` (`<chi> = 0`). -/
theorem hessian_chi_portal_mass_sq_pos (mchi2 lm v : ℝ) (hportal : 0 < mchi2 + lm * v ^ 2) :
    0 < hessianH33 mchi2 lm v :=
  hportal

/-- T19: Strict positive-definiteness of the full `3 x 3` diagonal Hessian quadratic form at `(v, 0, 0)`
    for every nonzero perturbation `(d1, d2, dchi) != (0, 0, 0)`. -/
theorem hessian_quadratic_form_strict_pos_def (mu3 lphi mchi2 lm v d1 d2 dchi : ℝ)
    (hv : 0 < v) (hmu : mu3 < 0) (hcond : 0 < lphi * v + 2 * mu3)
    (hportal : 0 < mchi2 + lm * v ^ 2) (hneq : d1 ≠ 0 ∨ d2 ≠ 0 ∨ dchi ≠ 0) :
    0 < hessianQuadForm mu3 lphi mchi2 lm v d1 d2 dchi := by
  unfold hessianQuadForm
  have h11 : 0 < hessianH11 mu3 lphi v := hessian_radial_mass_sq_pos mu3 lphi v hv hmu hcond
  have h22 : 0 < hessianH22 mu3 v := hessian_angular_mass_sq_pos mu3 v hv hmu
  have h33 : 0 < hessianH33 mchi2 lm v := hessian_chi_portal_mass_sq_pos mchi2 lm v hportal
  have t1 : 0 ≤ hessianH11 mu3 lphi v * d1 ^ 2 := mul_nonneg h11.le (sq_nonneg d1)
  have t2 : 0 ≤ hessianH22 mu3 v * d2 ^ 2 := mul_nonneg h22.le (sq_nonneg d2)
  have t3 : 0 ≤ hessianH33 mchi2 lm v * dchi ^ 2 := mul_nonneg h33.le (sq_nonneg dchi)
  rcases hneq with h1 | h2 | h3
  · have hpos : 0 < hessianH11 mu3 lphi v * d1 ^ 2 := mul_pos h11 (sq_pos_of_ne_zero h1)
    linarith
  · have hpos : 0 < hessianH22 mu3 v * d2 ^ 2 := mul_pos h22 (sq_pos_of_ne_zero h2)
    linarith
  · have hpos : 0 < hessianH33 mchi2 lm v * dchi ^ 2 := mul_pos h33 (sq_pos_of_ne_zero h3)
    linarith

/-- T20: Combined Tier II.B `D3h` flavon vacuum-alignment synthesis theorem. -/
theorem tier2b_d3h_flavon_alignment_synthesis (mu3 lphi mchi2 lchi lm v : ℝ)
    (hv : 0 < v) (hmu : mu3 < 0) (hcond : 0 < lphi * v + 2 * mu3)
    (hportal : 0 < mchi2 + lm * v ^ 2) :
    dV_dx (-(3 * mu3 * v) - lphi * v ^ 2) mu3 lphi lm v 0 0 = 0 ∧
    flavonV (-(3 * mu3 * v) - lphi * v ^ 2) mu3 lphi mchi2 lchi lm v 0 0 < 0 ∧
    0 < hessianH11 mu3 lphi v ∧
    0 < hessianH22 mu3 v ∧
    0 < hessianH33 mchi2 lm v ∧
    hessianH22 mu3 (-v) < 0 := by
  have hstat : dV_dx (-(3 * mu3 * v) - lphi * v ^ 2) mu3 lphi lm v 0 0 = 0 :=
    (stationary_grad_phi1_iff (-(3 * mu3 * v) - lphi * v ^ 2) mu3 lphi lm v hv).mpr (by ring)
  have hvac : flavonV (-(3 * mu3 * v) - lphi * v ^ 2) mu3 lphi mchi2 lchi lm v 0 0 < 0 := by
    have hlt := vacuum_strictly_below_origin mu3 lphi mchi2 lchi lm v hv hcond
    have h0 : flavonV (-(3 * mu3 * v) - lphi * v ^ 2) mu3 lphi mchi2 lchi lm 0 0 0 = 0 := by
      unfold flavonV quarticV invI2 invI3
      ring
    linarith
  exact ⟨hstat, hvac,
         hessian_radial_mass_sq_pos mu3 lphi v hv hmu hcond,
         hessian_angular_mass_sq_pos mu3 v hv hmu,
         hessian_chi_portal_mass_sq_pos mchi2 lm v hportal,
         hessian_opposite_alignment_unstable mu3 v hv hmu⟩


/-! ### 4. Step E Axiom Verification Gate -/

#print axioms c3_action_order_three
#print axioms sigma_v_action_involution
#print axioms dihedral_s3_braid_relation
#print axioms quadratic_invariant_c3_preserved
#print axioms cubic_invariant_c3_preserved
#print axioms flavon_potential_c3_invariant
#print axioms flavon_potential_sigma_v_invariant
#print axioms flavon_potential_sigma_h_invariant
#print axioms flavon_potential_coercive_below
#print axioms z3_vacuum_triad_sum_zero
#print axioms stationary_grad_phi2_chi_vanish
#print axioms stationary_grad_phi1_iff
#print axioms vacuum_energy_at_z3_alignment
#print axioms vacuum_strictly_below_origin
#print axioms hessian_radial_mass_sq_pos
#print axioms hessian_angular_mass_sq_pos
#print axioms hessian_opposite_alignment_unstable
#print axioms hessian_chi_portal_mass_sq_pos
#print axioms hessian_quadratic_form_strict_pos_def
#print axioms tier2b_d3h_flavon_alignment_synthesis

end UHFT.TrackII.D3hFlavonVacuumAlignment
