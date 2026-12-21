import Erdos176.Layers.Reading

/-! Retain the last outgoing site in the late exterior test. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

lemma corrected (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hx : core k j x)
    {s : ℤ} (hs : 0 < s) (ht : s ≤ k) :
    ((k:ℤ)-1)*sampled k j f x s-2*((k:ℤ)-1)*|contrast k j f x| ≤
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
  simp only [he,sum_sub_distrib,← mul_sum,← sum_filter]
  unfold B at hb
  unfold A sampled
  rw [← mul_sum]
  linarith only [hb]

lemma later (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 0 < j) (hu : j ≤ k) :
    -(3*((k:ℤ)-1)*variance k j f)-((k:ℤ)-1)*amountOut k j f ≤
      bracket k (test k j f) (fun P => outer k f (flipped k P)) := by
  let H : Smooth.Vector := fun P => outer k f (flipped k P)
  let T (x : ℤ) := ((k:ℤ)-1)*sampled k j f x ((k:ℤ)+1-j)-2*((k:ℤ)-1)*|contrast k j f x|
  have hh : ∀ x ∈ strip k j, T x ≤ ∑ d ∈ used k x, contrast k j f x*
      (H (ray j x d)+V k f (x+((k:ℤ)+1-j)*d : ℤ)) := by
    intro x hx
    have hc := (mem_filter.mp hx).2
    refine le_trans (corrected safe hk hc (by omega : 0 < (k:ℤ)+1-j) (by omega)) (le_of_eq ?_)
    exact sum_congr rfl fun d hd => by unfold H;rw [ray_late hk hu hc hd]
  have hd := drop_period safe.sign hk hu ((k:ℤ)+1-j) H T hh
  have he : (∑ x ∈ strip k j, |contrast k j f x|)=variance k j f := contrast_tally safe.sign j k
  simp only [T,sum_sub_distrib,← mul_sum,he] at hd
  simp only [amountOut,outgoing,Nat.cast_zero,add_zero,sum_neg_distrib]
  unfold H at hd
  linarith only [hd]

lemma beyond_bound (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 0 < j) (hm : 2*(j+1) ≤ k) :
    -(6*((k:ℤ)-1)*variance k j f)-4*((k:ℤ)-1)*height k j*shortage k j -
    ((k:ℤ)-1)*amountOut k j f ≤ bracket k (test k j f) (beyond k f) := by
  have he := probe_early safe hk hj hm
  have hl := later safe hk hj (by omega)
  simp only [bracket,beyond,Smooth.both,mul_add,sum_add_distrib] at he hl ⊢
  linarith only [he,hl]

end Erdos176.Layers
