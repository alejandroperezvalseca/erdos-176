import Erdos176.Layers.Rebate

/-! Use the two column rebates in a product with a reversed test. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Mirror

lemma cropped_at (hs : Period.Signs f) (k i j : ℕ) (x : ℤ) :
    (∑ d ∈ used k x, contrast k j f x*cropped k i f (flipped k (ray j x d))) ≤
    (∑ d ∈ used k x, contrast k j f x*contrast k i f (x+Mirror.gap k i j*d)) +
      2*(height k i:ℤ)*(((leaves k i j x).card:ℤ)*magnitude k j f x) := by
  let c := 2*(height k i:ℤ)*magnitude k j f x
  have he : (∑ d ∈ used k x, if ¬core k i (x+Mirror.gap k i j*d) then c else 0) ≤
      2*(height k i:ℤ)*(((leaves k i j x).card:ℤ)*magnitude k j f x) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    unfold c leaves
    exact le_of_eq (by ring)
  refine le_trans ?_ (add_le_add_right he _)
  rw [← sum_add_distrib]
  refine sum_le_sum (fun d hd => ?_)
  rw [cropped,flip_ray]
  by_cases hh : core k i (x+Mirror.gap k i j*d)
  · simp only [if_pos hh,if_neg (not_not.mpr hh),add_zero,le_refl]
  · rw [if_neg hh,if_pos hh,mul_zero]
    have hl := neg_le_abs (contrast k j f x*contrast k i f (x+Mirror.gap k i j*d))
    rw [abs_mul,contrast_abs hs,contrast_abs hs] at hl
    have hu := mul_le_mul_of_nonneg_left (mag_le hs k i (x+Mirror.gap k i j*d))
      (magnitude_nonneg hs k j x)
    unfold c
    linarith only [hl,hu]


lemma cropped_sum (safe : Safe (k^2) k f) (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1) (hl : 0 < i) :
    (∑ P ∈ field k, test k j f P*cropped k i f (flipped k P)) ≤
      (height k i:ℤ)*variance k j f +
      2*(height k i:ℤ)*((i:ℤ)*variance k j f-lost k i j*balance k j f) := by
  have hk : 1 ≤ k := by omega
  have hh : j ≤ k := by omega
  rw [sum_lift hk hh,variance,balance,mul_sum, mul_sum,mul_sum,
    ← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_le_sum (fun b hb => ?_)
  have hb' := mem_range.mp hb
  have hs := sum_le_sum (s:=range (height k j)) (fun t _ =>
    cropped_at safe.sign k i j (Center.cell k j b t))
  rw [sum_add_distrib,← mul_sum] at hs
  have hu := col_cross_shift (i:=i) (s:=-Mirror.gap k i j) safe hk hh
    (by unfold Mirror.gap;omega) (by unfold Mirror.gap;omega) (by unfold Mirror.gap;omega) hb'
  simp only [neg_mul,sub_neg_eq_add] at hu
  exact hs.trans (add_le_add hu (mul_le_mul_of_nonneg_left (lost_le safe.sign hi hj hl hb') (by positivity)))

lemma extra_sum (hs : Period.Signs f) (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1) (hl : 0 < i) :
    (∑ P ∈ field k, Restore.paid k i j f P) ≤
      (i:ℤ)*variance k i f-extra k i j*balance k i f := by
  rw [Restore.sum_paid (by omega),variance,balance,mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun _ hb => extra_le hs hi hj hl (mem_range.mp hb)

lemma reflected (safe : Safe (k^2) k f) (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1) (hl : 0 < i) :
    (∑ P ∈ field k, test k j f P*test k i f (flipped k P)) ≤
      (height k i:ℤ)*variance k j f +
      2*(height k i:ℤ)*((i:ℤ)*variance k j f-lost k i j*balance k j f) +
      2*(height k j:ℤ)*((i:ℤ)*variance k i f-extra k i j*balance k i f) := by
  have hk : 1 ≤ k := by omega
  have hh := sum_le_sum (s:=field k) (fun _ hP => Restore.remove safe.sign hk i j hP)
  rw [sum_add_distrib,← mul_sum,flip_sum hk] at hh
  exact hh.trans (add_le_add (cropped_sum safe hi hj hl)
    (mul_le_mul_of_nonneg_left (extra_sum safe.sign hi hj hl) (by positivity)))

#print axioms reflected

end Erdos176.Layers
