import Erdos176.Interior.Threshold
import Erdos176.Trim.Cutoff
import Erdos176.Truncation.Cutoff
import Erdos176.Cap.Bound
import Erdos176.Stability.Bound
import Erdos176.Mersenne

/-! Goss's conjecture for all sufficiently large lengths. -/
namespace Erdos176

theorem goss_one_mod_four (k : ℕ) (hk : 218 ≤ k) (hm : k%4=1) : ForcesTwo (k^2) k :=
  Stability.from_impossible (fun _ safe => Truncation.one safe hk hm)

theorem goss_three_mod_four (k : ℕ) (hk : 218 ≤ k) (hm : k%4=3) : ForcesTwo (k^2) k :=
  Stability.from_impossible (fun _ safe => Truncation.three safe hk hm)

theorem goss_short_divisor (k : ℕ) (hd : Smooth.short k) : ForcesTwo (k^2) k :=
  Stability.from_impossible (fun _ safe => Smooth.by_short safe hd)

theorem goss_large (k : ℕ) (hk : 218 ≤ k) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact Goss.even_case k (by omega) he
  by_cases hm : k%4=1
  · exact goss_one_mod_four k (by omega) hm
  exact goss_three_mod_four k (by omega) (by omega)

theorem exact_mersenne_large (m n : ℕ) (hm : 8 ≤ m) :
    ForcesTwo n (2^m-1) ↔ (2^m-1)^2 ≤ n := by
  have hh : 2^8 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) hm
  have hk : 218 ≤ 2^m-1 := by norm_num at hh; omega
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

theorem exact255 (n : ℕ) : ForcesTwo n 255 ↔ 65025 ≤ n :=
  exact_mersenne_large 8 n (by decide)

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
#print axioms Erdos176.exact255
#print axioms Erdos176.exact511
#print axioms Erdos176.exact1023
