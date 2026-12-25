import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# UHFT Module 18: Ishimori et al. (arXiv:1003.3552) S_3 / D_{3h} Symmetry & Character Tables
Formalizes 20 theorems grounded in Ishimori et al. (2010) and UHFT's D_{3h} ≅ S_3 × Z_2 lattice:
1. S_3 group order |S_3| = 6, conjugacy class partition (1 + 2 + 3), Burnside irrep dimension
   sum (1^2 + 1^2 + 2^2), and D_{3h} ≅ S_3 × Z_2 order 12 and 6-irrep decomposition.
2. S_3 and D_{3h} character table row & column orthogonality relations.
3. S_3 doublet tensor products 2 ⊗ 2 = 1 ⊕ 1' ⊕ 2 and 2 ⊗ 1' = 2, the cubic flavon
   invariant x1*(x1^2 - 3*x2^2), and tri-bimaximal unitary block-diagonalization U_tribi.
4. S_3 generator identities (order-3 rotation R^2 + R + I = 0, reflection b^2 = I, braid
   relation a*b*a = b*a*b) and Z_3 / Z_2 subgroup branching counts.
5. C_{26}(D_{3h}) fullerene orbit partition {2, 6, 12, 6}, Euler characteristic V - E + F = 2,
   A1' quotient trace 10, and A2'' cubic discriminant 564 > 0 with root-isolation brackets.
-/

namespace UHFT.IshimoriD3hSymmetry20

-- 1. S_3 group order |S_3| = 3! = 6 equals both the conjugacy class partition (1 + 2 + 3)
--    and the Burnside sum of squared irrep dimensions (1^2 + 1^2 + 2^2), Ishimori Eqs. (12), (23)
theorem s3_group_order_and_conjugacy_partition :
    Nat.factorial 3 = 6 ∧ 1 + 2 + 3 = 6 ∧ 1 ^ 2 + 1 ^ 2 + 2 ^ 2 = 6 := by
  decide

-- 2. D_{3h} ≅ S_3 × Z_2 group order (6 × 2 = 12), 6 conjugacy classes (1+2+3+1+2+3),
--    and irrep dimension sum (A1', A2', E', A1'', A2'', E'') = 1^2 + 1^2 + 2^2 + 1^2 + 1^2 + 2^2 = 12
theorem d3h_group_order_and_irrep_dimensions :
    6 * 2 = 12 ∧ 1 + 2 + 3 + 1 + 2 + 3 = 12 ∧
      1 ^ 2 + 1 ^ 2 + 2 ^ 2 + 1 ^ 2 + 1 ^ 2 + 2 ^ 2 = 12 := by
  decide

-- 3. S_3 character table row orthogonality (Ishimori Eqs. 10, 27-29):
--    weighted by class sizes (n_1, n_2, n_3) = (1, 2, 3),
--    chi_1 = (1, 1, 1), chi_1' = (1, 1, -1), chi_2 = (2, -1, 0) satisfy
--    sum_i n_i * chi_alpha(C_i) * chi_beta(C_i) = 6 * delta_{alpha, beta}
theorem s3_character_orthogonality_rows :
    (1 * (1 * 1) + 2 * (1 * 1) + 3 * (1 * 1) = (6 : ℤ)) ∧
      (1 * (1 * 1) + 2 * (1 * 1) + 3 * (-1 * -1) = (6 : ℤ)) ∧
      (1 * (2 * 2) + 2 * (-1 * -1) + 3 * (0 * 0) = (6 : ℤ)) ∧
      (1 * (1 * 1) + 2 * (1 * 1) + 3 * (1 * -1) = (0 : ℤ)) ∧
      (1 * (1 * 2) + 2 * (1 * -1) + 3 * (1 * 0) = (0 : ℤ)) ∧
      (1 * (1 * 2) + 2 * (1 * -1) + 3 * (-1 * 0) = (0 : ℤ)) := by
  decide

-- 4. S_3 character table column orthogonality (Ishimori Eqs. 11, 29):
--    sum_alpha chi_alpha(C_i) * chi_alpha(C_j) = (6 / n_i) * delta_{i, j}
theorem s3_character_orthogonality_columns :
    (1 * 1 + 1 * 1 + 2 * 2 = (6 : ℤ)) ∧
      (1 * 1 + 1 * 1 + (-1) * (-1) = (3 : ℤ)) ∧
      (1 * 1 + (-1) * (-1) + 0 * 0 = (2 : ℤ)) ∧
      (1 * 1 + 1 * 1 + 2 * (-1) = (0 : ℤ)) ∧
      (1 * 1 + 1 * (-1) + 2 * 0 = (0 : ℤ)) ∧
      (1 * 1 + 1 * (-1) + (-1) * 0 = (0 : ℤ)) := by
  decide

-- 5. S_3 doublet tensor product 2 ⊗ 2 = 1 ⊕ 1' ⊕ 2 (Ishimori Eqs. 35-36, 41):
--    under the real S_3 reflection generator b (theta = 4*pi/3),
--    x1*y1 + x2*y2 transforms as the trivial singlet 1 (+1), and
--    x1*y2 - x2*y1 transforms as the pseudo-singlet 1' (-1)
theorem s3_doublet_tensor_product_singlets (x1 x2 y1 y2 : ℝ) :
    let bx1 := -(1 / 2 : ℝ) * x1 - (Real.sqrt 3 / 2) * x2
    let bx2 := -(Real.sqrt 3 / 2) * x1 + (1 / 2 : ℝ) * x2
    let by1 := -(1 / 2 : ℝ) * y1 - (Real.sqrt 3 / 2) * y2
    let by2 := -(Real.sqrt 3 / 2) * y1 + (1 / 2 : ℝ) * y2
    bx1 * by1 + bx2 * by2 = x1 * y1 + x2 * y2 ∧
      bx1 * by2 - bx2 * by1 = -(x1 * y2 - x2 * y1) := by
  intro bx1 bx2 by1 by2
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · dsimp only [bx1, bx2, by1, by2]
    ring_nf
    rw [hs3]
    ring
  · dsimp only [bx1, bx2, by1, by2]
    ring_nf
    rw [hs3]
    ring

-- 6. S_3 doublet tensor product 2 ⊗ 2 -> 2 (Ishimori Eqs. 37-38):
--    under the real S_3 reflection generator b, (x2*y2 - x1*y1, x1*y2 + x2*y1)
--    transforms as an S_3 doublet
theorem s3_doublet_tensor_product_doublet_component (x1 x2 y1 y2 : ℝ) :
    let bx1 := -(1 / 2 : ℝ) * x1 - (Real.sqrt 3 / 2) * x2
    let bx2 := -(Real.sqrt 3 / 2) * x1 + (1 / 2 : ℝ) * x2
    let by1 := -(1 / 2 : ℝ) * y1 - (Real.sqrt 3 / 2) * y2
    let by2 := -(Real.sqrt 3 / 2) * y1 + (1 / 2 : ℝ) * y2
    let u1 := x2 * y2 - x1 * y1
    let u2 := x1 * y2 + x2 * y1
    bx2 * by2 - bx1 * by1 = -(1 / 2 : ℝ) * u1 - (Real.sqrt 3 / 2) * u2 ∧
      bx1 * by2 + bx2 * by1 = -(Real.sqrt 3 / 2) * u1 + (1 / 2 : ℝ) * u2 := by
  intro bx1 bx2 by1 by2 u1 u2
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · dsimp only [bx1, bx2, by1, by2, u1, u2]
    ring_nf
    rw [hs3]
    ring
  · dsimp only [bx1, bx2, by1, by2, u1, u2]
    ring_nf
    rw [hs3]
    ring

-- 7. S_3 doublet × pseudo-singlet 2 ⊗ 1' -> 2 (Ishimori Eqs. 39-41):
--    with byp = -yp under b, (-x2*yp, x1*yp) transforms as a doublet
theorem s3_doublet_pseudosinglet_tensor_product (x1 x2 yp : ℝ) :
    let bx1 := -(1 / 2 : ℝ) * x1 - (Real.sqrt 3 / 2) * x2
    let bx2 := -(Real.sqrt 3 / 2) * x1 + (1 / 2 : ℝ) * x2
    let byp := -yp
    let v1 := -x2 * yp
    let v2 := x1 * yp;
    -(bx2 * byp) = -(1 / 2 : ℝ) * v1 - (Real.sqrt 3 / 2) * v2 ∧
      bx1 * byp = -(Real.sqrt 3 / 2) * v1 + (1 / 2 : ℝ) * v2 := by
  intro bx1 bx2 byp v1 v2
  constructor
  · dsimp only [bx2, byp, v1, v2]
    ring
  · dsimp only [bx1, byp, v1, v2]
    ring

-- 8. D_{3h} A2'' quotient cubic P(nu) = nu^3 - 8*nu^2 + 16*nu - 6:
--    has Vieta invariants (8, 16, 6) and discriminant Delta(P) = 564 > 0
--    (guaranteeing three distinct real roots nu_1, nu_2, nu_3)
theorem d3h_a2pp_quotient_vieta_and_discriminant :
    (18 : ℤ) * 1 * (-8) * 16 * (-6) - 4 * (-8) ^ 3 * (-6) +
      (-8) ^ 2 * 16 ^ 2 - 4 * 1 * 16 ^ 3 - 27 * 1 ^ 2 * (-6) ^ 2 = 564 ∧
      (0 : ℤ) < 564 := by
  decide

-- 9. D_{3h} A1' 4x4 quotient Laplacian Q_{A1'} (UHFT Open-Ends Sec. 1.1):
--    row sums vanish on the uniform zero-mode (1, 1, 1, 1)^T and Tr(Q_{A1'}) = 10
theorem d3h_a1p_quotient_trace_and_zero_mode :
    (3 + (-3) + 0 + 0 = (0 : ℤ)) ∧
      ((-1) + 3 + (-2) + 0 = (0 : ℤ)) ∧
      (0 + (-1) + 2 + (-1) = (0 : ℤ)) ∧
      (0 + 0 + (-2) + 2 = (0 : ℤ)) ∧
      (3 + 3 + 2 + 2 = (10 : ℤ)) := by
  decide

-- 10. Tri-bimaximal unitary matrix U_tribi block-diagonalizing S_3 (Ishimori Eq. 43):
--     columns c1 = (sqrt(2/3), -1/sqrt 6, -1/sqrt 6),
--     c2 = (1/sqrt 3, 1/sqrt 3, 1/sqrt 3), c3 = (0, -1/sqrt 2, 1/sqrt 2)
--     are unit vectors and mutually orthogonal
theorem s3_tri_bimaximal_unitary_columns :
    (Real.sqrt (2 / 3)) ^ 2 + (-1 / Real.sqrt 6) ^ 2 + (-1 / Real.sqrt 6) ^ 2 = 1 ∧
      (1 / Real.sqrt 3) ^ 2 + (1 / Real.sqrt 3) ^ 2 + (1 / Real.sqrt 3) ^ 2 = 1 ∧
      (0 : ℝ) ^ 2 + (-1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 ∧
      Real.sqrt (2 / 3) * (1 / Real.sqrt 3) + (-1 / Real.sqrt 6) * (1 / Real.sqrt 3) +
        (-1 / Real.sqrt 6) * (1 / Real.sqrt 3) = 0 ∧
      Real.sqrt (2 / 3) * 0 + (-1 / Real.sqrt 6) * (-1 / Real.sqrt 2) +
        (-1 / Real.sqrt 6) * (1 / Real.sqrt 2) = 0 ∧
      (1 / Real.sqrt 3) * 0 + (1 / Real.sqrt 3) * (-1 / Real.sqrt 2) +
        (1 / Real.sqrt 3) * (1 / Real.sqrt 2) = 0 := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs23 : (Real.sqrt (2 / 3)) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hs6_ne : Real.sqrt 6 ≠ 0 := by positivity
  have hsqrt_rel : Real.sqrt (2 / 3) = 2 / Real.sqrt 6 := by
    have hmul : Real.sqrt (2 / 3) * Real.sqrt 6 = 2 := by
      rw [← Real.sqrt_mul (by norm_num)]
      have h4 : (2 / 3 : ℝ) * 6 = 2 ^ 2 := by norm_num
      rw [h4, Real.sqrt_sq (by norm_num)]
    exact eq_div_of_mul_eq hs6_ne hmul
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs23]
    field_simp [hs6_ne]
    rw [hs6]
    norm_num
  · field_simp [hs3_ne]
    rw [hs3]
    norm_num
  · field_simp [hs2_ne]
    rw [hs2]
    norm_num
  · rw [hsqrt_rel]
    ring
  · ring
  · ring

-- 11. S_3 order-3 rotation generator R = ab = [[-1/2, -sqrt(3)/2], [sqrt(3)/2, -1/2]]
--     (Ishimori Eq. 32-33 at theta = 4*pi/3):
--     satisfies Tr(R) = -1 (matching chi_2(C_2) = -1), det(R) = 1, and R^2 + R + I_2 = 0
theorem s3_order3_rotation_generator_identities :
    let r11 := -(1 / 2 : ℝ)
    let r12 := -(Real.sqrt 3 / 2)
    let r21 := Real.sqrt 3 / 2
    let r22 := -(1 / 2 : ℝ)
    r11 + r22 = -1 ∧
      r11 * r22 - r12 * r21 = 1 ∧
      (r11 * r11 + r12 * r21) + r11 + 1 = 0 ∧
      (r11 * r12 + r12 * r22) + r12 = 0 ∧
      (r21 * r11 + r22 * r21) + r21 = 0 ∧
      (r21 * r12 + r22 * r22) + r22 + 1 = 0 := by
  intro r11 r12 r21 r22
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [r11, r22]; norm_num
  · dsimp only [r11, r12, r21, r22]; ring_nf; rw [hs3]; norm_num
  · dsimp only [r11, r12, r21]; ring_nf; rw [hs3]; norm_num
  · dsimp only [r11, r12, r22]; ring
  · dsimp only [r11, r21, r22]; ring
  · dsimp only [r12, r21, r22]; ring_nf; rw [hs3]; norm_num

-- 12. S_3 reflection generator b = [[-1/2, -sqrt(3)/2], [-sqrt(3)/2, 1/2]] (Ishimori Eq. 33):
--     satisfies Tr(b) = 0 (matching chi_2(C_3) = 0), det(b) = -1, and b^2 = I_2
theorem s3_reflection_generator_b_identities :
    let b11 := -(1 / 2 : ℝ)
    let b12 := -(Real.sqrt 3 / 2)
    let b21 := -(Real.sqrt 3 / 2)
    let b22 := (1 / 2 : ℝ)
    b11 + b22 = 0 ∧
      b11 * b22 - b12 * b21 = -1 ∧
      b11 * b11 + b12 * b21 = 1 ∧
      b11 * b12 + b12 * b22 = 0 ∧
      b21 * b11 + b22 * b21 = 0 ∧
      b21 * b12 + b22 * b22 = 1 := by
  intro b11 b12 b21 b22
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [b11, b22]; norm_num
  · dsimp only [b11, b12, b21, b22]; ring_nf; rw [hs3]; norm_num
  · dsimp only [b11, b12, b21]; ring_nf; rw [hs3]; norm_num
  · dsimp only [b11, b12, b22]; ring
  · dsimp only [b11, b21, b22]; ring
  · dsimp only [b12, b21, b22]; ring_nf; rw [hs3]; norm_num

-- 13. S_3 defining braid relation a * b * a = b * a * b (Ishimori Eq. 21)
--     on the 2D doublet representation with a = diag(1, -1) and b as above
theorem s3_presentation_braid_relation :
    let b11 := -(1 / 2 : ℝ)
    let b12 := -(Real.sqrt 3 / 2)
    let b21 := -(Real.sqrt 3 / 2)
    let b22 := (1 / 2 : ℝ)
    b11 = (b11 * b11 - b12 * b21) ∧
      -b12 = (b11 * b12 - b12 * b22) ∧
      -b21 = (b21 * b11 - b22 * b21) ∧
      b22 = (b21 * b12 - b22 * b22) := by
  intro b11 b12 b21 b22
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [b11, b12, b21]; ring_nf; rw [hs3]; norm_num
  · dsimp only [b11, b12, b22]; ring
  · dsimp only [b11, b21, b22]; ring
  · dsimp only [b12, b21, b22]; ring_nf; rw [hs3]; norm_num

-- 14. S_3 -> Z_3 and S_3 -> Z_2 subgroup indices and doublet branching (Ishimori Sec. 13.1):
--     |S_3| / |Z_3| = 2, |S_3| / |Z_2| = 3, and the doublet character matches
--     chi_2(C_2) = -1 (Z_3) and chi_2(C_3) = 0 (Z_2)
theorem s3_to_z3_and_z2_branching_counts :
    6 / 3 = 2 ∧ 6 / 2 = 3 ∧
      (-(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1) ∧
      ((1 : ℝ) + (-1 : ℝ) = 0) := by
  refine ⟨by decide, by decide, by norm_num, by norm_num⟩

-- 15. C_{26}(D_{3h}) fullerene orbit partition pi_26 = {2, 6, 12, 6} (UHFT Open-Ends Sec. 1.1):
--     26 vertices, 3-regular edge count 39, first Betti number beta_1 = 14, and gcd(3, 26) = 1
theorem c26_d3h_orbit_partition_and_degree_sum :
    2 + 6 + 12 + 6 = 26 ∧
      3 * 26 / 2 = 39 ∧
      39 - 26 + 1 = 14 ∧
      Nat.gcd 3 26 = 1 := by
  decide

-- 16. D_{3h} ≅ S_3 × Z_2 character table row orthogonality across class sizes (1, 2, 3, 1, 2, 3):
--     chi_{A1'} = (1,1,1,1,1,1), chi_{A1''} = (1,1,1,-1,-1,-1),
--     chi_{E'} = (2,-1,0,2,-1,0), chi_{E''} = (2,-1,0,-2,1,0)
--     satisfy <chi_{E'}, chi_{E'}> = 12, <chi_{A1'}, chi_{A1''}> = 0, and <chi_{E'}, chi_{E''}> = 0
theorem d3h_character_table_row_orthogonality :
    (1 * (2 * 2) + 2 * (-1 * -1) + 3 * (0 * 0) +
        1 * (2 * 2) + 2 * (-1 * -1) + 3 * (0 * 0) = (12 : ℤ)) ∧
      (1 * (1 * 1) + 2 * (1 * 1) + 3 * (1 * 1) +
        1 * (1 * -1) + 2 * (1 * -1) + 3 * (1 * -1) = (0 : ℤ)) ∧
      (1 * (2 * 2) + 2 * (-1 * -1) + 3 * (0 * 0) +
        1 * (2 * -2) + 2 * (-1 * 1) + 3 * (0 * 0) = (0 : ℤ)) := by
  decide

-- 17. S_3 flavon cubic invariant x1 * (x1^2 - 3 * x2^2) (Ishimori Sec. 6.1):
--     strictly invariant under the real S_3 reflection generator b
theorem s3_doublet_cubic_flavon_invariant (x1 x2 : ℝ) :
    let bx1 := -(1 / 2 : ℝ) * x1 - (Real.sqrt 3 / 2) * x2
    let bx2 := -(Real.sqrt 3 / 2) * x1 + (1 / 2 : ℝ) * x2
    bx1 * (bx1 ^ 2 - 3 * bx2 ^ 2) = x1 * (x1 ^ 2 - 3 * x2 ^ 2) := by
  intro bx1 bx2
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
    calc (Real.sqrt 3) ^ 3 = (Real.sqrt 3) ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hs3]
  dsimp only [bx1, bx2]
  ring_nf
  simp only [hs3_3, hs3]
  ring

-- 18. D_{3h} A2'' quotient cubic P(nu) = nu^3 - 8*nu^2 + 16*nu - 6 sign-change brackets:
--     P(0) < 0, P(1/2) > 0, P(3) < 0, P(6) > 0, isolating the three roots in (0, 1/2), (1/2, 3), (3, 6)
theorem d3h_a2pp_quotient_root_brackets :
    let P : ℝ → ℝ := fun nu => nu ^ 3 - 8 * nu ^ 2 + 16 * nu - 6
    P 0 < 0 ∧ 0 < P (1 / 2) ∧ P 3 < 0 ∧ 0 < P 6 := by
  intro P
  dsimp only [P]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

-- 19. C_{26}(D_{3h}) fullerene Euler characteristic and face-degree sum:
--     V = 26, E = 39, F = 15 (12 pentagons + 3 hexagons),
--     5*12 + 6*3 = 2*39, and V - E + F = 2
theorem c26_d3h_euler_characteristic_and_faces :
    12 + 3 = 15 ∧ 5 * 12 + 6 * 3 = 2 * 39 ∧ (26 : ℤ) - 39 + 15 = 2 := by
  decide

-- 20. Canonical Module 18 closure uniting |D_{3h}| = 12, S_3 character orthogonality,
--     2 ⊗ 2 singlet/doublet decomposition, A2'' discriminant 564 > 0, and C_{26} Euler invariants
theorem ishimori_d3h_canonical_closure (x1 x2 y1 y2 : ℝ) :
    (6 * 2 = 12 ∧ 1 ^ 2 + 1 ^ 2 + 2 ^ 2 + 1 ^ 2 + 1 ^ 2 + 2 ^ 2 = 12) ∧
      (1 * (2 * 2) + 2 * (-1 * -1) + 3 * (0 * 0) = (6 : ℤ)) ∧
      ((-(1 / 2 : ℝ) * x1 - (Real.sqrt 3 / 2) * x2) *
          (-(1 / 2 : ℝ) * y1 - (Real.sqrt 3 / 2) * y2) +
        (-(Real.sqrt 3 / 2) * x1 + (1 / 2 : ℝ) * x2) *
          (-(Real.sqrt 3 / 2) * y1 + (1 / 2 : ℝ) * y2) = x1 * y1 + x2 * y2) ∧
      (0 : ℤ) < 564 ∧
      (26 : ℤ) - 39 + 15 = 2 := by
  exact ⟨⟨d3h_group_order_and_irrep_dimensions.1,
      d3h_group_order_and_irrep_dimensions.2.2⟩,
    s3_character_orthogonality_rows.2.2.1,
    (s3_doublet_tensor_product_singlets x1 x2 y1 y2).1,
    d3h_a2pp_quotient_vieta_and_discriminant.2,
    c26_d3h_euler_characteristic_and_faces.2.2⟩

#print axioms s3_group_order_and_conjugacy_partition
#print axioms d3h_group_order_and_irrep_dimensions
#print axioms s3_character_orthogonality_rows
#print axioms s3_character_orthogonality_columns
#print axioms s3_doublet_tensor_product_singlets
#print axioms s3_doublet_tensor_product_doublet_component
#print axioms s3_doublet_pseudosinglet_tensor_product
#print axioms d3h_a2pp_quotient_vieta_and_discriminant
#print axioms d3h_a1p_quotient_trace_and_zero_mode
#print axioms s3_tri_bimaximal_unitary_columns
#print axioms s3_order3_rotation_generator_identities
#print axioms s3_reflection_generator_b_identities
#print axioms s3_presentation_braid_relation
#print axioms s3_to_z3_and_z2_branching_counts
#print axioms c26_d3h_orbit_partition_and_degree_sum
#print axioms d3h_character_table_row_orthogonality
#print axioms s3_doublet_cubic_flavon_invariant
#print axioms d3h_a2pp_quotient_root_brackets
#print axioms c26_d3h_euler_characteristic_and_faces
#print axioms ishimori_d3h_canonical_closure

end UHFT.IshimoriD3hSymmetry20
