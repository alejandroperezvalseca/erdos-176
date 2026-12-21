import Erdos176.Interior.Threshold
import Erdos176.Trim.Cutoff
import Erdos176.Mirror.Cutoff
import Erdos176.Cap.Bound
import Erdos176.Stability.Bound
import Erdos176.Mersenne

/-! Goss's conjecture for all sufficiently large lengths. -/
namespace Erdos176

theorem goss_one_mod_four (k : ℕ) (hk : 422 ≤ k) (hm : k%4=1) : ForcesTwo (k^2) k :=
  Stability.from_impossible (fun _ safe => Mirror.one safe hk hm)

theorem goss_three_mod_four (k : ℕ) (hk : 376 ≤ k) (hm : k%4=3) : ForcesTwo (k^2) k :=
  Stability.from_impossible (fun _ safe => Mirror.three safe hk hm)

theorem goss_short_divisor (k : ℕ) (hd : Mirror.short_divisor k) : ForcesTwo (k^2) k :=
  Stability.from_impossible (fun _ safe => Mirror.by_short_divisor safe hd)

theorem goss_large (k : ℕ) (hk : 422 ≤ k) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact Goss.even_case k (by omega) he
  by_cases hm : k%4=1
  · exact goss_one_mod_four k (by omega) hm
  exact goss_three_mod_four k (by omega) (by omega)

theorem exact_mersenne_large (m n : ℕ) (hm : 9 ≤ m) :
    ForcesTwo n (2^m-1) ↔ (2^m-1)^2 ≤ n := by
  have hh : 2^9 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) hm
  have hk : 376 ≤ 2^m-1 := by norm_num at hh; omega
  have hd : 4 ∣ (2:ℕ)^m := by
    refine ⟨2^(m-2), ?_⟩
    rw [show (4:ℕ)=2^2 by decide, ← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ m)]
  have he : 2^m-1+1 = 2*2^(m-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤m)]
    omega
  constructor
  · intro hn
    exact le_of_not_gt (fun h => mersenne_lower (m-1) (2^m-1) n (by omega) he h hn)
  · exact Four.enlarge (goss_three_mod_four _ hk (by omega))

theorem exact511 (n : ℕ) : ForcesTwo n 511 ↔ 261121 ≤ n :=
  exact_mersenne_large 9 n (by decide)

theorem exact1023 (n : ℕ) : ForcesTwo n 1023 ↔ 1046529 ≤ n :=
  exact_mersenne_large 10 n (by decide)

end Erdos176
#print axioms Erdos176.goss_one_mod_four
#print axioms Erdos176.goss_three_mod_four
#print axioms Erdos176.goss_short_divisor
#print axioms Erdos176.goss_large
#print axioms Erdos176.exact_mersenne_large
#print axioms Erdos176.exact511
#print axioms Erdos176.exact1023
