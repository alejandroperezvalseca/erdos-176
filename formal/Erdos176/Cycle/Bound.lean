import Erdos176.Cycle.Threshold
import Erdos176.Stability.Bound
import Erdos176.Mersenne

/-! Goss's conjecture for all sufficiently large lengths. -/
namespace Erdos176

theorem goss_large (k : ℕ) (hk : 57284 ≤ k) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact Goss.even_case k (by omega) he
  exact Stability.from_impossible (fun _ safe => Cycle.no_joint safe hk (by omega))

theorem exact_mersenne_large (m n : ℕ) (hm : 16 ≤ m) :
    ForcesTwo n (2^m-1) ↔ (2^m-1)^2 ≤ n := by
  have hh : 2^16 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) hm
  have hk : 57284 ≤ 2^m-1 := by norm_num at hh; omega
  have he : 2^m-1+1 = 2*2^(m-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤m)]
    omega
  constructor
  · intro hn
    exact le_of_not_gt (fun h => mersenne_lower (m-1) (2^m-1) n (by omega) he h hn)
  · exact Four.enlarge (goss_large _ hk)

end Erdos176
#print axioms Erdos176.goss_large
#print axioms Erdos176.exact_mersenne_large
