import Erdos176.Linear.Contradiction
import Erdos176.Goss.Threshold
import Erdos176.PrimeLower

/-! A sublinear error around k(k−1) when k+1 has a small odd divisor. -/
namespace Erdos176

open Linear
set_option maxHeartbeats 850000

/-- Cover a positive integer k with m intervals of length H. -/
lemma Linear.ceil_cover (k H : ℕ) (hk : 1≤k) (hh : 1≤H) :
    (k-1)/H+1 ≤ k ∧ k ≤ ((k-1)/H+1)*H := by
  have he := Nat.mod_add_div (k-1) H
  have ht := Nat.mod_lt (k-1) hh
  have hu := Nat.div_le_self (k-1) H
  rw [Nat.succ_mul,Nat.mul_comm _ H]
  omega

/-- The extra m sites force discrepancy two as soon as mH ≥ k. -/
theorem linear_term (k H r m : ℕ) (hH : 10000≤H) (hl : H^100≤k) (hk : k%2=1)
    (hr : 3≤r) (ho : r%2=1) (hd : r ∣ k+1) (hrH : r≤H) (hm : m≤k) (hx : k≤m*H) :
    ForcesTwo (k*(k-1)+m) k := by
  have sc : Scale k H := ⟨hH,hl⟩
  have h7 := sc.seven
  letI : NeZero k := ⟨by omega⟩
  rw [Nat.mul_comm k (k-1)]
  apply Stability.from_impossible
  intro f safe
  obtain ⟨M⟩ := obtain_model (m:=m) (f:=f) safe sc
    (by omega : 2*((k+1)/2)=k+1) hm hx hr ho hd hrH
  exact M.impossible

/-- The upper bound k(k−1)+⌈k/H⌉ in terms of the least forcing length. -/
theorem N₂_linear (k H r : ℕ) (hH : 10000≤H) (hl : H^100≤k) (hk : k%2=1)
    (hr : 3≤r) (ho : r%2=1) (hd : r ∣ k+1) (hrH : r≤H) :
    N₂ k ≤ k*(k-1)+((k-1)/H+1) := by
  obtain ⟨hm,hx⟩ := ceil_cover k H (by omega) (by omega)
  exact N₂_le (linear_term k H r _ hH hl hk hr ho hd hrH hm hx)

/-- Quantitative bounds at any prime satisfying the divisor condition. -/
theorem N₂_prime_linear (p H r : ℕ) (hp : Nat.Prime p) (hH : 10000≤H) (hl : H^100≤p)
    (hr : 3≤r) (ho : r%2=1) (hd : r ∣ p+1) (hrH : r≤H) :
    p*(p-1)+2 ≤ N₂ p ∧ N₂ p ≤ p*(p-1)+((p-1)/H+1) := by
  have hs : Scale p H := ⟨hH,hl⟩
  have hk := hs.seven
  obtain ⟨hm,hx⟩ := ceil_cover p H (by omega) (by omega)
  have he := linear_term p H r _ hH hl (PrimeLower.odd hp (by omega)) hr ho hd hrH hm hx
  exact ⟨le_of_not_gt (fun h => prime_lower p _ hp (by omega) h (N₂_forces_of he)),N₂_le he⟩

end Erdos176
