import Erdos176.Mirror.Omissions
import Erdos176.Center.Periodic

/-! First impose the restriction on the opposite site. Then remove its extra steps. -/
namespace Erdos176.Mirror
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 850000

def cropped (k i : ℕ) (f : ℕ → ℤ) (P : ℤ × ℤ) :=
  if core k i (idx i P) then contrast k i f (idx i P) else 0

lemma mag_le (hs : Period.Signs f) (k i : ℕ) (y : ℤ) :
    magnitude k i f y ≤ 2*(height k i:ℤ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (column_bound hs k i (index k y))
  unfold magnitude
  rcases at_sign hs y with hh|hh <;> rw [hh] <;> linarith

lemma flip_ray (k i j : ℕ) (x d : ℤ) :
    idx i (flipped k (ray j x d)) = x + gap k i j*d := by
  simp only [idx,flipped,ray,gap]
  ring

lemma bound_crop (hs : Period.Signs f) (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1)
    (hx : core k j x) :
    (∑ d ∈ used k x, contrast k j f x*cropped k i f (flipped k (ray j x d))) ≤
    (∑ d ∈ used k x, contrast k j f x*contrast k i f (x+gap k i j*d)) +
      2*rim i*(height k i:ℤ)*magnitude k j f x := by
  let c := 2*(height k i:ℤ)*magnitude k j f x
  have hc : 0 ≤ c := mul_nonneg (by positivity) (magnitude_nonneg hs _ _ _)
  have he : (∑ d ∈ used k x, if ¬core k i (x+gap k i j*d) then c else 0) ≤
      2*rim i*(height k i:ℤ)*magnitude k j f x := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hn : ((leaves k i j x).card:ℤ) ≤ rim i := by exact_mod_cast card_leaves hi hj hx
    refine le_trans (mul_le_mul_of_nonneg_right hn hc) ?_
    unfold c
    exact le_of_eq (by ring)
  refine le_trans ?_ (add_le_add_right he _)
  rw [← sum_add_distrib]
  refine sum_le_sum (fun d hd => ?_)
  rw [cropped,flip_ray]
  by_cases hh : core k i (x+gap k i j*d)
  · simp only [if_pos hh,if_neg (not_not.mpr hh),add_zero,le_refl]
  · rw [if_neg hh,if_pos hh,mul_zero]
    have hl := neg_le_abs (contrast k j f x*contrast k i f (x+gap k i j*d))
    rw [abs_mul,contrast_abs hs,contrast_abs hs] at hl
    have hu := mul_le_mul_of_nonneg_left (mag_le hs k i (x+gap k i j*d))
      (magnitude_nonneg hs k j x)
    unfold c
    linarith only [hl,hu]

lemma crop_cross (safe : Safe (k^2) k f) (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1) :
    (∑ P ∈ field k, test k j f P*cropped k i f (flipped k P)) ≤
      (1+2*rim i)*(height k i:ℤ)*variance k j f := by
  have hk : 1 ≤ k := by omega
  have hh : j ≤ k := by omega
  rw [sum_lift hk hh,variance,mul_sum]
  refine sum_le_sum (fun b hb => ?_)
  have hb' := mem_range.mp hb
  have hs := sum_le_sum (s:=range (height k j)) (fun _ hu =>
    bound_crop safe.sign hi hj (cell_core hb' (mem_range.mp hu)))
  rw [sum_add_distrib,← mul_sum,mag_sum j f hb'] at hs
  have hl := col_cross_shift (i:=i) (s:=-gap k i j) safe hk hh
    (by unfold gap;omega) (by unfold gap;omega) (by unfold gap;omega) hb'
  simp only [neg_mul,sub_neg_eq_add] at hl
  linarith only [hl,hs]

lemma remove (hs : Period.Signs f) (hk : 1 ≤ k) (i j : ℕ) {P : ℤ × ℤ} (hP : P ∈ field k) :
    test k j f P*test k i f (flipped k P) ≤ test k j f P*cropped k i f (flipped k P)
      + 2*(height k j:ℤ)*loss k i f (flipped k P) := by
  have hn := ((mem_used hk).mp ((mem_field hk).mp (flipped_in hk hP)).2).1
  by_cases hi : core k i (idx i (flipped k P))
  · by_cases hd : (flipped k P).2 ∈ steps k (idx i (flipped k P))
    · simp [test,selected,cropped,loss,missing,used,hi,hd,hn]
    simp only [test,selected,cropped,loss,missing,used,mem_erase,hi,hd,
      not_false_eq_true,and_true,and_false,if_true,if_false,mul_zero]
    have ht : |if selected k j P then contrast k j f (idx j P) else 0| ≤ 2*(height k j:ℤ) := by
      split
      · rw [contrast_abs hs]
        exact mag_le hs _ _ _
      · rw [abs_zero]
        positivity
    have hb := neg_le_abs (test k j f P * contrast k i f (idx i (flipped k P)))
    rw [abs_mul,contrast_abs hs] at hb
    have hv := mul_le_mul_of_nonneg_right ht (magnitude_nonneg hs k i (idx i (flipped k P)))
    unfold test selected used at *
    simp only [mem_erase] at *
    linarith only [hb,hv]
  · simp [test,selected,cropped,loss,missing,hi]

theorem opposite (safe : Safe (k^2) k f) (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1)
    (hr : k^2 ≤ (k-i)*(k+r)) :
    (∑ P ∈ field k, test k j f P*test k i f (flipped k P)) ≤
      (1+2*rim i)*(height k i:ℤ)*variance k j f + 2*r*(height k j:ℤ)*variance k i f := by
  have hk : 1 ≤ k := by omega
  have hh := sum_le_sum (s:=field k) (fun _ hP => remove safe.sign hk i j hP)
  rw [sum_add_distrib,← mul_sum,flip_sum hk] at hh
  have hu := mul_le_mul_of_nonneg_left (loss_le safe.sign (by omega : i < k) hr)
    (show (0:ℤ) ≤ 2*(height k j:ℤ) by positivity)
  linarith only [hh,hu,crop_cross safe hi hj]

end Erdos176.Mirror
