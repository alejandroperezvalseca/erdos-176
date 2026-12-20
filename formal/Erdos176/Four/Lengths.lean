import Erdos176.Four.Columns

/-! Count in the two possible column lengths at a given modulus. -/
namespace Erdos176.Four
open Finset
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 600000

lemma long_iff {n s u t r : ℕ} (he : n = u*s+t) (ht : t ≤ s) (hr : r<t) (i : ℕ) :
    r+i*s<n ↔ i<u+1 := by
  constructor
  · intro h
    by_contra hb
    have hh := Nat.mul_le_mul_right s (le_of_not_gt hb)
    rw [Nat.succ_mul] at hh
    omega
  · intro h
    have hh := Nat.mul_le_mul_right s (show i ≤ u by omega)
    omega

lemma short_iff {n s u t r : ℕ} (he : n = u*s+t) (ht : t ≤ r) (hr : r<s) (i : ℕ) :
    r+i*s<n ↔ i<u := by
  constructor
  · intro h
    by_contra hb
    have hh := Nat.mul_le_mul_right s (le_of_not_gt hb)
    omega
  · intro h
    have hh := Nat.mul_le_mul_right s h
    rw [Nat.succ_mul] at hh
    omega

def cap (e b L : ℤ) := e*(L^2-L)+b^2-L

lemma col_bound (hf : Period.Signs f) (n s p r l : ℕ) (e b : ℤ)
    (hlen : ∀ i, r+i*s<n ↔ i<l) (hl : l ≤ p+1) (hn : l ≤ n)
    (he : e^2=1) (hb : |ap l f r s| ≤ b) :
    2*e*column n f e s p r ≤ cap e b l := by
  have hh := congrArg (fun z => e*z) (column_count hf n s p r l e hlen hl hn)
  have he' := congrArg (fun z => z*(ap l f r s ^ 2-(l:ℤ))) he
  have h1 := abs_le.mp hb
  unfold cap
  linarith only [hh,he', mul_nonneg (sub_nonneg.mpr h1.2) (show 0 ≤ b+ap l f r s by omega)]

lemma tally_bound (hf : Period.Signs f) (n s p u t : ℕ) (e b c : ℤ)
    (hs : 0 < s) (ht : t ≤ s) (hu : u ≤ p) (hn : u+1 ≤ n)
    (hN : n = u*s+t) (he : e^2=1)
    (long : ∀ r, r<t → |ap (u+1) f r s| ≤ b)
    (short : ∀ r, t ≤ r → r<s → |ap u f r s| ≤ c) :
    2*e*tally n f e s p ≤ t*cap e b ((u:ℤ)+1) + ((s:ℤ)-t)*cap e c u := by
  rw [partition n f e s p hs,mul_sum]
  have h := Nat.add_sub_of_le ht
  conv => lhs; arg 1; arg 1; rw [← h]
  rw [sum_range_add]
  apply add_le_add
  · calc
      _ ≤ ∑ _ ∈ range t, cap e b ((u:ℤ)+1) := by
        apply sum_le_sum
        intro r hr
        rw [mem_range] at hr
        simpa only [Nat.cast_add, Nat.cast_one] using
          col_bound hf n s p r (u+1) e b (long_iff hN ht hr) (by omega) hn he (long r hr)
      _ = _ := by simp
  · calc
      _ ≤ ∑ _ ∈ range (s-t), cap e c u := by
        apply sum_le_sum
        intro r hr
        rw [mem_range] at hr
        have h1 : t ≤ t+r := by omega
        have h2 : t+r<s := by omega
        exact col_bound hf n s p (t+r) u e c (short_iff hN h1 h2) (by omega)
          (by omega) he (short _ h1 h2)
      _ = _ := by simp [Nat.cast_sub ht]

end Erdos176.Four
