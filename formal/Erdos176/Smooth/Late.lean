import Erdos176.Smooth.Indexed
import Erdos176.Smooth.NarrowPeriod

/-! At the opposite exterior site at most one position can be missing. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def clipped (k : ℕ) (f : ℕ → ℤ) (x : ℤ) :=
  if core k 0 x then contrast k 0 f x else 0

lemma ray_late (hk : 1 ≤ k) (hu : j ≤ k) (hx : core k j x)
    (hd : d ∈ used k x) (f : ℕ → ℤ) :
    outer k f (flipped k (ray j x d)) = clipped k f (x+((k:ℤ)+1-j)*d) := by
  have he : target k (flipped k (ray j x d)) = x-j*d := by simp only [target,ray,flipped];ring
  have hh : (flipped k (ray j x d)).1-(flipped k (ray j x d)).2=x+((k:ℤ)+1-j)*d := by
    simp only [ray,flipped]
    ring
  simp only [outer,selectOuter,he,hh,ray_origin hk hu hx hd,and_true,clipped]

lemma last_card (hk : 1 ≤ k) (hx : inside k x) {s : ℤ} (hs : 0 < s) (ht : s ≤ k) :
    ((used k x).filter (fun d => ¬core k 0 (x+s*d))).card ≤ 1 := by
  apply card_le_one.mpr
  have he (d : ℤ) (hd : d ∈ (used k x).filter (fun e => ¬core k 0 (x+s*e))) :
      x+s*d=(k:ℤ)^2-1 := by
    obtain ⟨hu,hn⟩ := mem_filter.mp hd
    have hh := between hx ((mem_used hk).mp hu).2 hs.le ht
    simp only [core,Nat.cast_zero,sub_zero,zero_mul,show ((k:ℤ)-1)*(k+1)=(k:ℤ)^2-1 by ring] at hn
    unfold inside at hh
    omega
  intro a ha b hb
  exact mul_left_cancel₀ hs.ne' (add_left_cancel ((he _ ha).trans (he _ hb).symm))

lemma late_loss (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hx : core k j x) (hj : j ≤ k)
    {s : ℤ} (hs : 0 < s) (ht : s ≤ k) :
    -(4*((k:ℤ)-1)*|contrast k j f x|) ≤
    ∑ d ∈ used k x, contrast k j f x*(clipped k f (x+s*d)+V k f (x+s*d : ℤ)) := by
  let F (d : ℤ) := contrast k j f x*contrast k 0 f (x+s*d)
  let A (d : ℤ) := contrast k j f x * atIdx f (x+s*d)
  let B := (used k x).filter (fun d => ¬core k 0 (x+s*d))
  have he (d : ℤ) :
      contrast k j f x*(clipped k f (x+s*d)+V k f (x+s*d : ℤ)) =
      ((k:ℤ)-1)*A d-(if ¬core k 0 (x+s*d) then F d else 0) := by
    unfold F A clipped
    by_cases h : core k 0 (x+s*d)
    · rw [if_pos h,if_neg (not_not.mpr h),diff_eq hk]
      ring
    rw [if_neg h,if_pos h,diff_eq hk]
    ring
  have hh (d : ℤ) (_ : d ∈ B) : F d ≤ 2*((k:ℤ)-1)*|contrast k j f x| := by
    have hc := magnitude_bound safe.sign k 0 (x+s*d)
    rw [height_int (by omega : 2*0<k),Nat.cast_zero,mul_zero,sub_zero] at hc
    refine le_trans (le_abs_self _) ?_
    unfold F
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have hc := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul] at hc
  have hz : (B.card:ℤ) ≤ 1 := by exact_mod_cast last_card hk (core_in hx) hs ht
  have hq : (0:ℤ) ≤ k-1 := by omega
  have hb := hc.trans (mul_le_of_le_one_left (by positivity) hz)
  have hv := mul_le_mul_of_nonneg_left (step_lower safe hk hx hj (by omega : -(j:ℤ) ≤ s) ht hs.ne') hq
  simp only [he,sum_sub_distrib,← mul_sum,← sum_filter]
  unfold B at hb
  unfold A
  linarith only [hb,hv]

lemma probe_late (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 0 < j) (hu : j ≤ k) :
    -(5*((k:ℤ)-1)*variance k j f) ≤
      bracket k (test k j f) (fun P => outer k f (flipped k P)) := by
  let H : Vector := fun P => outer k f (flipped k P)
  let T (x : ℤ) := -(4*((k:ℤ)-1)*|contrast k j f x|)
  have hh : ∀ x ∈ strip k j, T x ≤ ∑ d ∈ used k x, contrast k j f x*
      (H (ray j x d)+V k f (x+((k:ℤ)+1-j)*d : ℤ)) := by
    intro x hx
    have hc := (mem_filter.mp hx).2
    refine le_trans (late_loss safe hk hc hu (by omega : 0 < (k:ℤ)+1-j) (by omega)) (le_of_eq ?_)
    exact sum_congr rfl fun d hd => by unfold H;rw [ray_late hk hu hc hd]
  have hd := drop_period safe.sign hk hu ((k:ℤ)+1-j) H T hh
  have he : (∑ x ∈ strip k j, |contrast k j f x|)=variance k j f := contrast_tally safe.sign j k
  simp only [T,sum_neg_distrib,← mul_sum,he] at hd
  unfold H at hd
  linarith only [hd]

end Erdos176.Smooth
