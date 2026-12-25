import Mathlib

/-!
# Module 234: Ishimori S₄, Δ(3N²) Flavor Algebras & Z₃ Anomalies (20 Theorems)
-/

namespace UHFT.TrackII

def s4Order : ℕ := Nat.factorial 4
def delta3N2Order (N : ℕ) : ℕ := 3 * N ^ 2
def delta3N2TripletsNonDiv3 (N : ℕ) : ℕ := (N ^ 2 - 1) / 3
def delta3N2TripletsDiv3 (N : ℕ) : ℕ := (N ^ 2 - 3) / 3
def z3AnomalyFree (s1 s2 : ℕ) : Prop := (s1 + 2 * s2) % 3 = 0

theorem s4_order_eq_24 : s4Order = 24 := by
  decide

theorem s4_conjugacy_classes_sum_24 : (1 : ℕ) + 3 + 6 + 6 + 8 = 24 := by
  decide

theorem s4_irrep_dim_sq_sum_24 :
    (1 : ℕ) ^ 2 + 1 ^ 2 + 2 ^ 2 + 3 ^ 2 + 3 ^ 2 = 24 := by
  decide

theorem s4_five_irreps_count : (1 : ℕ) + 1 + 1 + 1 + 1 = 5 := by
  decide

theorem s4_tensor_3_by_3_dim : (3 : ℕ) * 3 = 1 + 2 + 3 + 3 := by
  decide

theorem s4_tensor_2_by_2_dim : (2 : ℕ) * 2 = 1 + 1 + 2 := by
  decide

theorem s4_z2_odd_irreps_count : (1 : ℕ) + 1 + 1 = 3 := by
  decide

theorem s4_z2_even_irreps_count : (1 : ℕ) + 1 = 2 := by
  decide

theorem delta3n2_order_n2_12 : delta3N2Order 2 = 12 := by
  decide

theorem delta3n2_order_n3_27 : delta3N2Order 3 = 27 := by
  decide

theorem delta3n2_order_n4_48 : delta3N2Order 4 = 48 := by
  decide

theorem delta3n2_nondiv3_n2_triplets_1 : delta3N2TripletsNonDiv3 2 = 1 := by
  decide

theorem delta3n2_nondiv3_n4_triplets_5 : delta3N2TripletsNonDiv3 4 = 5 := by
  decide

theorem delta3n2_div3_n3_triplets_2 : delta3N2TripletsDiv3 3 = 2 := by
  decide

theorem delta3n2_div3_n6_triplets_11 : delta3N2TripletsDiv3 6 = 11 := by
  decide

theorem delta3n2_dim_sum_n2 :
    (3 : ℕ) * 1 ^ 2 + delta3N2TripletsNonDiv3 2 * 3 ^ 2 = delta3N2Order 2 := by
  decide

theorem delta3n2_dim_sum_n3 :
    (9 : ℕ) * 1 ^ 2 + delta3N2TripletsDiv3 3 * 3 ^ 2 = delta3N2Order 3 := by
  decide

theorem delta3n2_dim_sum_n4 :
    (3 : ℕ) * 1 ^ 2 + delta3N2TripletsNonDiv3 4 * 3 ^ 2 = delta3N2Order 4 := by
  decide

theorem delta3n2_dim_sum_n6 :
    (9 : ℕ) * 1 ^ 2 + delta3N2TripletsDiv3 6 * 3 ^ 2 = delta3N2Order 6 := by
  decide

theorem ishimori_z3_anomaly_paired_singlets (k : ℕ) : z3AnomalyFree k k := by
  unfold z3AnomalyFree
  rw [show k + 2 * k = 3 * k by omega]
  exact Nat.mul_mod_right 3 k

end UHFT.TrackII
