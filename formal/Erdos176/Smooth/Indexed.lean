import Erdos176.Smooth.Period
import Erdos176.Smooth.Triangle

/-! Collect products of a centered probe at the site from which it reads the progression. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

lemma read_by_site (hk : 1 ≤ k) (hj : j ≤ k) (f : ℕ → ℤ) (H : Vector) :
    bracket k (test k j f) H =
      ∑ x ∈ strip k j, ∑ d ∈ used k x, contrast k j f x*H (ray j x d) := by
  rw [bracket,sum_lift hk hj,strip,cells]

lemma interior_y (hk : 1 ≤ k) (hj : 0 < j) (hu : j ≤ k)
    (hx : core k j x) (hd : d ∈ used k x) : core k 0 (x+((k:ℤ)-j)*d) := by
  have he := ((mem_used hk).mp hd).2
  have hs : (0:ℤ) ≤ k-j := by omega
  have hh := between (core_in hx) he hs (by omega)
  rcases le_or_gt d 0 with h|h
  · have hl := mul_nonpos_of_nonneg_of_nonpos hs h
    have hu := mul_nonneg (show (0:ℤ) ≤ j by omega) (show (0:ℤ) ≤ k+1 by omega)
    simp only [core,Nat.cast_zero,sub_zero,zero_mul]
    exact ⟨hh.1,by linarith only [hx.2,hl,hu]⟩
  have hl := mul_pos (show (0:ℤ) < j by omega) h
  simp only [core,Nat.cast_zero,sub_zero,zero_mul]
  have hb : (1:ℤ) ≤ (j:ℤ)*d := by omega
  exact ⟨hh.1,by linarith only [he.2,hb]⟩

lemma ray_origin (hk : 1 ≤ k) (hj : j ≤ k) (hx : core k j x)
    (hd : d ∈ used k x) : core k 0 (x-j*d) := by
  have hh := nested hk hx (mem_erase.mp hd).2 (Nat.zero_le j) hj
  simpa only [Nat.cast_zero,sub_zero] using hh.1

lemma ray_back (hk : 1 ≤ k) (hj : 0 < j) (hu : j ≤ k)
    (hx : core k j x) (hd : d ∈ used k x) (f : ℕ → ℤ) :
    test k 0 f (flipped k (ray j x d)) = contrast k 0 f (x+((k:ℤ)-j)*d) := by
  rw [base_point hk (flipped_in hk (ray_field hk hx hu hd)),
    show (flipped k (ray j x d)).1=x+((k:ℤ)-j)*d by simp only [flipped,ray];ring,
    if_pos (interior_y hk hj hu hx hd)]

lemma cross_back (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 0 < j) (hu : j ≤ k) :
    bracket k (test k j f) (fun P => test k 0 f (flipped k P)) ≤
      ((k:ℤ)-1)*variance k j f := by
  by_cases he : j=k
  · subst j
    have hh : height k k=0 := by unfold height;omega
    simp only [bracket,sum_lift hk (le_refl k),hh,range_zero,sum_empty,sum_const_zero]
    exact mul_nonneg (show (0:ℤ) ≤ k-1 by omega) (var_pos safe.sign k k)
  rw [bracket,sum_lift hk hu]
  have hb (b : ℕ) (h : b ∈ range (k+1)) :
      (∑ r ∈ range (height k j), ∑ d ∈ used k (Center.cell k j b r),
        contrast k j f (Center.cell k j b r)*test k 0 f (flipped k (ray j (Center.cell k j b r) d))) ≤
        ((k:ℤ)-1)*spread k j f b := by
    have hh := col_cross_shift (i:=0) safe hk hu (s:=(j:ℤ)-k)
      (by omega) (by omega) (by omega) (mem_range.mp h)
    rw [height_int (by omega : 2*0<k),Nat.cast_zero,mul_zero,sub_zero] at hh
    refine le_trans (le_of_eq ?_) hh
    refine sum_congr rfl fun r hr => sum_congr rfl fun d hd => ?_
    rw [ray_back hk hj hu (cell_core (mem_range.mp h) (mem_range.mp hr)) hd,
      show (k:ℤ)-j = -((j:ℤ)-k) by ring,neg_mul,← sub_eq_add_neg]
  rw [variance,mul_sum]
  exact sum_le_sum hb

lemma ends_loss (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 0 < j) (hu : j ≤ k) :
    bracket k (test k j f) (ends k f) ≤ 2*((k:ℤ)-1)*variance k j f := by
  have h := test_cross safe hk hu hj
  rw [height_int (by omega : 2*0<k),Nat.cast_zero,mul_zero,sub_zero] at h
  have hh := cross_back safe hk hj hu
  simp only [bracket,ends,both,mul_add,sum_add_distrib] at hh ⊢
  linarith only [h,hh]

def readV (k j : ℕ) (f : ℕ → ℤ) (s : ℤ) (b d : Circle k) : ℤ :=
  V k f (b+(j+(s:Circle k))*d)

lemma ray_read (k j : ℕ) (f : ℕ → ℤ) (s x d : ℤ) :
    lift (readV k j f s) (ray j x d)=V k f (x+s*d : ℤ) := by
  simp only [lift,readV,ray,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  congr 1
  ring


lemma drop_period (hs : Period.Signs f) (hk : 1 ≤ k) (hj : j≤k)
    (s : ℤ) (X : Vector) (t : ℤ → ℤ)
    (he : ∀ x ∈ strip k j, t x ≤ ∑ d ∈ used k x, contrast k j f x*
      (X (ray j x d)+V k f (x+s*d : ℤ))) :
    (∑ x ∈ strip k j, t x)-((k:ℤ)-1)*variance k j f ≤ bracket k (test k j f) X := by
  have hh := (abs_le.mp (periodic_cross hs hk hj (H:=readV k j f s)
    (fun _ _ => V_bound hs hk _))).2
  rw [read_by_site hk hj] at hh ⊢
  simp only [ray_read] at hh
  have ht := sum_le_sum he
  simp only [mul_add,sum_add_distrib] at ht
  linarith only [ht,hh]

end Erdos176.Smooth
