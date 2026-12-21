import Erdos176.Goss.Range
import Erdos176.Goss.Threshold
import Erdos176.Goss.OneTwentySeven
import Erdos176.Cycle.Bound

/-! Exact thresholds at all lengths one less than a power of two.
The finite computations here stop at 63 and use one more input, 127. -/
namespace Erdos176

theorem exact_mersenne (m n : ℕ) (hm : 2 ≤ m) :
    ForcesTwo n (2^m-1) ↔ (2^m-1)^2 ≤ n := by
  by_cases hh : 8 ≤ m
  · exact exact_mersenne_large m n hh
  by_cases he : m=7
  · subst m
    exact exact127 n
  have h1 : 2^2 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) hm
  have h2 : (2:ℕ)^m ≤ 2^6 := Nat.pow_le_pow_right (by decide) (by omega)
  have hk : 2 ≤ 2^m-1 := by norm_num at h1; omega
  have hu : 2^m-1 ≤ 63 := by norm_num at h2; omega
  have hp : 2^m-1+1 = 2*2^(m-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤m)]
    omega
  constructor
  · intro hn
    exact le_of_not_gt (fun h => mersenne_lower (m-1) (2^m-1) n hk hp h hn)
  · exact Four.enlarge (Goss.through63 _ hk hu)

theorem N₂_mersenne (m : ℕ) (hm : 2 ≤ m) : N₂ (2^m-1) = (2^m-1)^2 :=
  N₂_eq_of (fun n => exact_mersenne m n hm)

end Erdos176

#print axioms Erdos176.exact_mersenne
#print axioms Erdos176.N₂_mersenne
