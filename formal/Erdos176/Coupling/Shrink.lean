import Erdos176.Coupling.Weight

/-! An affine lower bound on the variance after the first pair of rows is removed. -/
namespace Erdos176.Coupling
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

lemma trim_column {a : ℤ} (ha : 2 ≤ a) (h : |x-y| ≤ 2) (s : ℤ) :
    a*((s+2)^2-x^2) ≤ (a-2)*(s^2-y^2)+2*(s+a)^2 := by
  have hh : 0 ≤ 4-(y-x)^2 := by
    have hu := abs_le.mp h
    linarith only [mul_nonneg (show 0 ≤ 2+(x-y) by omega)
      (show 0 ≤ 2-(x-y) by omega)]
  have he := mul_nonneg (mul_nonneg (by omega : 0≤a) (by omega : 0≤a-2)) hh
  linarith only [he,sq_nonneg (2*y-a*(y-x))]

theorem trim_one {a : ℤ} (hs : Period.Signs f) (hk : 3≤k) (ha : 2 ≤ a) :
    a*variance k 0 f ≤ (a-2)*variance k 1 f+2*((k:ℤ)+1)*((k:ℤ)-3+a)^2 := by
  have hh (b : ℕ) :
      a*spread k 0 f b ≤ (a-2)*spread k 1 f b+2*((k:ℤ)-3+a)^2 := by
    have hu := move_column hs (by omega : 2*1<k) b
    rw [Nat.cast_one,mul_one] at hu
    simp only [spread,height_int (by omega : 2*0<k),height_int (by omega : 2*1<k),
      Nat.cast_zero,Nat.cast_one]
    linarith only [trim_column ha hu ((k:ℤ)-3)]
  have he := sum_le_sum (s:=range (k+1)) (fun b _ => hh b)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_range] at he
  push_cast at he
  unfold variance
  linarith only [he]

#print axioms trim_one

end Erdos176.Coupling
