import Erdos176.Interior.Mask
import Erdos176.Odd.Bundle

/-! Control the change of variance under removal of the first and last rows. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

lemma move_column (hs : Period.Signs f) (hj : 2*j<k) (b : ℕ) :
    |column k 0 f b-column k j f b| ≤ 2*(j:ℤ) := by
  rw [Interior.column_full,abs_sub_comm]
  exact Odd.shorten_estimate hs hj b

lemma shrink_column (hs : Period.Signs f) (hj : 2*j<k) (b : ℕ) :
    spread k 0 f b-8*j*((k:ℤ)-1-j) ≤ spread k j f b := by
  have hh := abs_add_le (column k 0 f b) (column k j f b)
  have he := hh.trans (add_le_add (column_bound hs k 0 b) (column_bound hs k j b))
  have ht := mul_le_mul (move_column hs hj b) he (abs_nonneg _) (by positivity)
  rw [← abs_mul] at ht
  have hl := (abs_le.mp ht).1
  simp only [spread,height_int (by omega : 2*0<k),height_int hj,Nat.cast_zero] at hl ⊢
  linarith only [hl]

theorem shrink (hs : Period.Signs f) (hj : 2*j<k) :
    variance k 0 f-8*((k:ℤ)+1)*j*(k-1-j) ≤ variance k j f := by
  have hh := sum_le_sum (s:=range (k+1)) (fun b _ => shrink_column hs hj b)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] at hh
  unfold variance
  linarith only [hh]

end Erdos176.Smooth
