import Erdos176.Quartic.Kernel
import Erdos176.Quartic.Weight

/-! Transport the grouped kernel inequality back to integers. -/
namespace Erdos176.Quartic
open Finset
set_option maxHeartbeats 800000

lemma weight_cast (n q x z d : ℕ) :
    (weight n q (x-z,d) : ℚ) = clipped (raw n) ((x:ℚ)-z) (n-((x:ℚ)-z)-q*d) := by
  by_cases hz : z < x
  · have hz' : (z:ℚ) < x := by exact_mod_cast hz
    have ep : 0 < (x:ℚ)-z := by linarith
    have ea : ((x-z:ℕ):ℚ) = (x:ℚ)-z := Nat.cast_sub hz.le
    by_cases hn : x-z+q*d < n
    · have h1 : ((x-z:ℕ):ℚ)+q*d < n := by exact_mod_cast hn
      have h2 : 0 < (n:ℚ)-((x:ℚ)-z)-q*d := by linarith
      unfold clipped
      rw [if_pos ⟨ep,h2⟩]
      unfold weight wt raw
      push_cast [Nat.cast_sub hn.le,Nat.cast_sub hz.le]
      ring
    have h1 : (n:ℚ) ≤ ((x-z:ℕ):ℚ)+q*d := by exact_mod_cast le_of_not_gt hn
    have h2 : ¬ (0 < (x:ℚ)-z ∧ 0 < (n:ℚ)-((x:ℚ)-z)-q*d) := by
      intro h
      linarith [h.2]
    unfold clipped
    rw [if_neg h2]
    simp [weight,wt,Nat.sub_eq_zero_of_le (le_of_not_gt hn)]
  · have h1 : (x:ℚ) ≤ z := by exact_mod_cast le_of_not_gt hz
    have h2 : ¬ (0 < (x:ℚ)-z ∧ 0 < (n:ℚ)-((x:ℚ)-z)-q*d) := fun h =>
      (not_lt.mpr h1) (sub_pos.mp h.1)
    unfold clipped
    rw [if_neg h2]
    simp [weight,wt,Nat.sub_eq_zero_of_le (le_of_not_gt hz)]

lemma moved_cast (n h r c z x d : ℕ) :
    ((∑ i ∈ range (h+1), moved n (h+r) i c z (x,d) : ℤ) : ℚ) =
    kernel h n ((x:ℚ)-z) (n-((x:ℚ)-z)-r*(d+(c:ℚ))) (d+(c:ℚ)) := by
  unfold kernel group moved
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [weight_cast]
  push_cast
  congr 1 <;> ring

def coeff (n q i r : ℕ) (x : ℕ × ℕ) :=
  moved n q i 0 0 x - moved n q i 1 r x - moved n q i 1 0 x + moved n q i 2 r x

lemma coeff_sum (n h r : ℕ) (hr : 1 ≤ r) (x : ℕ × ℕ) :
    0 ≤ ∑ i ∈ range (h+1), coeff n (h+r) i r x := by
  obtain ⟨x,d⟩ := x
  have hr' : 1 ≤ (r:ℚ) := by exact_mod_cast hr
  let y := (n:ℚ)-x-r*d
  have hh := kernel_nonneg h n r x y d hr' (Nat.cast_nonneg _) (by unfold y; ring)
  unfold coeff
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
  apply (Int.cast_nonneg_iff (R:=ℚ)).mp
  rw [Int.cast_add,Int.cast_sub,Int.cast_sub,moved_cast,moved_cast,moved_cast,moved_cast]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, sub_zero]
  rw [show (n:ℚ)-((x:ℚ)-r)-r*((d:ℚ)+1)=y by unfold y; ring,
    show (n:ℚ)-x-r*((d:ℚ)+1)=y-r by unfold y; ring,
    show (n:ℚ)-((x:ℚ)-r)-r*((d:ℚ)+2)=y-r by unfold y; ring]
  exact hh

end Erdos176.Quartic
