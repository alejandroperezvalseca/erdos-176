import Erdos176.Goss.Gram

/-!
Direct derivation of the upper-triangular entries assembled in goss_form.hpp.
The allowed slots form an integer interval which may be empty.
-/

namespace Erdos176.Goss.Pivots
open Finset
set_option maxHeartbeats 650000

def lowerSlot (k n d i : ℕ) := k-1-(n-1-i)/d
def pastSlot (k d i r : ℕ) := min (i/d+1) (k-r)
def slotCount (k n d i r : ℕ) : ℤ :=
  ((pastSlot k d i r - lowerSlot k n d i : ℕ) : ℤ)

lemma cut_sum (lo hi k : ℕ) (hh : hi ≤ k) :
    (∑ t ∈ range k, if lo ≤ t ∧ t < hi then (1:ℤ) else 0) = ((hi-lo:ℕ) : ℤ) := by
  rw [← sum_filter]
  have e : (∑ _t ∈ (range k).filter (fun t => lo ≤ t ∧ t < hi), (1:ℤ)) =
      ∑ _ ∈ range (hi-lo), (1:ℤ) := by
    refine sum_bij' (fun t _ => t-lo) (fun u _ => lo+u) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter,mem_range] at ht
      change t-lo ∈ range (hi-lo)
      rw [mem_range]
      omega
    · intro t ht
      rw [mem_range] at ht
      change lo+t ∈ (range k).filter (fun t => lo ≤ t ∧ t < hi)
      simp only [mem_filter,mem_range]
      omega
    · intro t ht
      simp only [mem_filter,mem_range] at ht
      change lo+(t-lo)=t
      omega
    · intro t _
      change lo+t-lo=t
      omega
    · exact fun _ _ => rfl
  rw [e,sum_const,card_range,nsmul_eq_mul,mul_one]

/-- At a fixed first slot the second one is determined by the distance. -/
lemma visits_offset {k a d i j t r : ℕ} (hd : 0 < d)
    (hi : a+t*d=i) (hj : i+r*d=j) :
    visits k a d j = if t+r < k then 1 else 0 := by
  have he (v : ℕ) : a+v*d=j ↔ v=t+r := by
    rw [← hj, ← hi, add_assoc, ← Nat.add_mul, Nat.add_left_cancel_iff]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_right hd h, fun h => congrArg (· * d) h⟩
  simp [visits,he]

/-- Eliminate the start for one fixed pair of slots. -/
lemma starts_at {k n d i t r : ℕ} (hd : 0 < d) (hi : i < n) (ht : t < k) :
    (∑ a ∈ range (n-(k-1)*d),
      if a+t*d=i ∧ t+r < k then (1:ℤ) else 0) =
    if lowerSlot k n d i ≤ t ∧ t < pastSlot k d i r then 1 else 0 := by
  have hleft := Nat.le_div_iff_mul_le (x := t) (y := i) hd
  have hright := Nat.le_div_iff_mul_le (x := k-1-t) (y := n-1-i) hd
  rw [Nat.sub_mul] at hright
  have hmul := Nat.mul_le_mul_right d (show t ≤ k-1 by omega)
  unfold lowerSlot pastSlot
  split_ifs with h
  · have hs : i-t*d ∈ range (n-(k-1)*d) := mem_range.mpr (by omega)
    have he (a : ℕ) : a+t*d=i ∧ t+r < k ↔ a=i-t*d := by omega
    simp [he,hs]
  · apply sum_eq_zero
    intro a ha
    rw [mem_range] at ha
    exact if_neg (by omega)

/-- A step contribution when j = i + r d, including the diagonal r = 0. -/
theorem incidence {k n d i j r : ℕ} (hd : 0 < d) (hi : i < n) (hj : i+r*d=j) :
    (∑ a ∈ range (n-(k-1)*d), window k a d i j) = slotCount k n d i r := by
  have he (a t : ℕ) :
      (if a+t*d=i then (1:ℤ) else 0) * visits k a d j =
        if a+t*d=i ∧ t+r < k then 1 else 0 := by
    by_cases h : a+t*d=i
    · simp [h,visits_offset hd h hj]
    simp [h]
  unfold window
  simp only [show ∀ a, visits k a d i = ∑ t ∈ range k, if a+t*d=i then (1:ℤ) else 0 from
    fun _ => rfl,sum_mul,he]
  rw [sum_comm]
  unfold slotCount
  rw [← cut_sum _ _ k (by unfold pastSlot; omega)]
  exact sum_congr rfl fun _ ht => starts_at hd hi (mem_range.mp ht)

lemma missed {k a d i : ℕ} (h : ¬d ∣ i-a) : visits k a d i = 0 := by
  apply sum_eq_zero
  intro t _
  apply if_neg
  intro he
  apply h
  rw [← he,Nat.add_sub_cancel_left]
  exact dvd_mul_left _ _

lemma has_slot {k a d i : ℕ} (h : visits k a d i ≠ 0) : ∃ t < k, a+t*d=i := by
  by_contra! hno
  exact h (sum_eq_zero fun t ht => if_neg (hno t (mem_range.mp ht)))

lemma miss_step {k a d i j : ℕ} (h : ¬d ∣ j-i) : window k a d i j = 0 := by
  unfold window
  by_cases h1 : visits k a d i = 0
  · rw [h1,zero_mul]
  by_cases h2 : visits k a d j = 0
  · rw [h2,mul_zero]
  obtain ⟨t,_,ht⟩ := has_slot h1
  obtain ⟨u,_,hu⟩ := has_slot h2
  exfalso
  apply h
  rw [← ht,← hu,Nat.add_sub_add_left]
  exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)

/-- Entry of a regular step in the upper triangle. -/
def entry (k n d i j : ℕ) : ℤ :=
  if d ∣ j-i then slotCount k n d i ((j-i)/d) else 0

theorem regular_entry {k i j : ℕ} (hi : i < k^2) (hij : i ≤ j) :
    regular k i j = ∑ d ∈ range k, entry k (k^2) (d+1) i j := by
  apply sum_congr rfl
  intro d _
  unfold entry
  split_ifs with h
  · have hh : i + (j-i)/(d+1)*(d+1)=j := by rw [Nat.div_mul_cancel h]; omega
    exact incidence (by omega) hi hh
  exact sum_eq_zero fun _ _ => miss_step h

theorem terminal_slot {k i : ℕ} (hi : i < k^2) :
    visits k 0 (k+1) i = if k+1 ∣ i then 1 else 0 := by
  split_ifs with h
  · have he : 0 + 0*(k+1) = 0 := by simp
    have hu : 0 + (i/(k+1))*(k+1) = i := by rw [Nat.div_mul_cancel h]; simp
    have hl : 0 + i/(k+1) < k := by
      rw [zero_add,Nat.div_lt_iff_lt_mul (by omega),Nat.mul_add,mul_one]
      rw [sq] at hi
      omega
    rw [visits_offset (k := k) (by omega) he hu,if_pos hl]
  exact missed (by simpa using h)

end Erdos176.Goss.Pivots
#print axioms Erdos176.Goss.Pivots.regular_entry
