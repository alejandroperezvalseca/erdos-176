import Erdos176.Layers.Reading

/-! Retain the sign of a sampled row in the cross term of two tests. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

lemma forward_at (hs : Period.Signs f) (hk : 1 ≤ k) (hx : core k j x) (i : ℕ) :
    (∑ d ∈ used k x, contrast k j f x*contrast k i f (x-((j:ℤ)-i)*d)) ≤
    (height k i:ℤ)*(incoming k j i f x-magnitude k j f x) +
      contrast k j f x*(column k i f (index k x)-around k i f (index k x) (j-i:ℤ)) := by
  let t := (j:ℤ)-i
  let y := x-t*((k:ℤ)-x/k)
  have he : (∑ d ∈ used k x, column k i f (index k (x-t*d))) =
      around k i f (index k x) t-column k i f (index k y)-column k i f (index k x) := by
    rw [sum_used hk (core_in hx),around_steps,mul_zero,sub_zero]
  have hc : contrast k j f x*column k i f (index k y) ≤ (height k i:ℤ)*magnitude k j f x := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul,contrast_abs hs,mul_comm]
    exact mul_le_mul_of_nonneg_right (column_bound hs k i _) (magnitude_nonneg hs k j x)
  have ha : (∑ d ∈ used k x, contrast k i f (x-t*d)) =
      (height k i:ℤ)*(∑ d ∈ used k x, atIdx f (x-t*d)) -
      (around k i f (index k x) t-column k i f (index k y)-column k i f (index k x)) := by
    simp only [contrast,sum_sub_distrib,← mul_sum,he]
  rw [← mul_sum,ha,incoming,sampled,show (i:ℤ)-j= -t by unfold t;ring]
  simp only [neg_mul,← sub_eq_add_neg]
  unfold t at *
  linarith only [hc]

lemma forward (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : j≤k) (hi : i < j) :
    bracket k (test k j f) (test k i f) ≤ (height k i:ℤ)*(amountIn k j i f-variance k j f) := by
  rw [bracket,sum_lift hk hj,amountIn,strip,cells,variance,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro b hb
  have he := sum_le_sum (s:=range (height k j)) fun _ hr =>
    forward_at safe.sign hk (cell_core (mem_range.mp hb) (mem_range.mp hr)) i
  simp only [cell_index (mem_range.mp hb),sum_add_distrib,← mul_sum,← sum_mul,
    sum_sub_distrib,mag_sum j f (mem_range.mp hb),contrast_sum j f (mem_range.mp hb),zero_mul,add_zero] at he
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun r hr => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [ray_test hk (cell_core (mem_range.mp hb) (mem_range.mp hr)) hj hd hi.le]

lemma at_ends (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 0 < j) (hu : j ≤ k) :
    bracket k (test k j f) (ends k f) ≤ ((k:ℤ)-1)*amountIn k j 0 f := by
  have he := forward safe hk hu hj
  rw [height_int (by omega : 2*0<k),Nat.cast_zero,mul_zero,sub_zero] at he
  have hh := cross_back safe hk hj hu
  simp only [bracket,ends,Smooth.both,mul_add,sum_add_distrib] at he hh ⊢
  linarith only [he,hh]

#print axioms forward

end Erdos176.Layers
