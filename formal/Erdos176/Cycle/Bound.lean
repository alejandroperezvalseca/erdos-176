import Erdos176.Cap.Bound
import Erdos176.Stability.Bound
import Erdos176.Mersenne

/-! Goss's conjecture for all sufficiently large lengths. -/
namespace Erdos176

theorem goss_one_mod_four (k : ℕ) (hk : 5769 ≤ k) (hm : k%4=1) : ForcesTwo (k^2) k :=
  Stability.from_impossible (fun _ safe => Cap.no_one safe hk hm)

theorem goss_three_mod_four (k : ℕ) (hk : 5597 ≤ k) (hm : k%4=3) : ForcesTwo (k^2) k :=
  Stability.from_impossible (fun _ safe => Cap.no_three safe hk hm)

theorem goss_large (k : ℕ) (hk : 5769 ≤ k) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact Goss.even_case k (by omega) he
  by_cases hm : k%4=1
  · exact goss_one_mod_four k (by omega) hm
  exact goss_three_mod_four k (by omega) (by omega)

theorem exact_mersenne_large (m n : ℕ) (hm : 13 ≤ m) :
    ForcesTwo n (2^m-1) ↔ (2^m-1)^2 ≤ n := by
  have hh : 2^13 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) hm
  have hk : 5769 ≤ 2^m-1 := by norm_num at hh; omega
  have he : 2^m-1+1 = 2*2^(m-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤m)]
    omega
  constructor
  · intro hn
    exact le_of_not_gt (fun h => mersenne_lower (m-1) (2^m-1) n (by omega) he h hn)
  · exact Four.enlarge (goss_large _ hk)

end Erdos176
#print axioms Erdos176.goss_one_mod_four
#print axioms Erdos176.goss_three_mod_four
#print axioms Erdos176.goss_large
#print axioms Erdos176.exact_mersenne_large
