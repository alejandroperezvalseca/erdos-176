import Erdos176.Smooth.Indexed

/-! The early exterior term loses at most twice the mass of the missing positions. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

lemma ray_early (hk : 1 ≤ k) (hj : 0 < j) (hu : j ≤ k) (hx : core k j x)
    (hd : d ∈ used k x) (f : ℕ → ℤ) :
    outer k f (ray j x d) =
      if d ∈ early k j x then contrast k 0 f (x-((j:ℤ)+1)*d) else 0 := by
  have he : target k (ray j x d) = x+((k:ℤ)-j)*d := by simp only [target,ray];ring
  have hh : (ray j x d).1-(ray j x d).2=x-((j:ℤ)+1)*d := by simp only [ray];ring
  simp only [outer,selectOuter,he,hh,interior_y hk hj hu hx hd,and_true,early,mem_filter,hd,true_and]

lemma early_sum (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 0 < j) (hu : 2*(j+1) ≤ k)
    (hx : core k j x) :
    |∑ d ∈ used k x, (outer k f (ray j x d)+V k f (x+(-((j:ℤ)+1))*d : ℤ))| ≤
      ((k:ℤ)-1)*(2+2*((misses k j x).card:ℤ)) := by
  let t (d : ℤ) := x-((j:ℤ)+1)*d
  let F (d : ℤ) := outer k f (ray j x d)+V k f (x+(-((j:ℤ)+1))*d : ℤ)
  have he : early k j x ⊆ used k x := filter_subset _ _
  have hn := card_le_card he
  have ha := card_used hk (core_in hx)
  have hh := extend_row safe (t:=(j:ℤ)+1) (by omega) (by omega) he (fun _ hd => (mem_filter.mp hd).2)
  have hx1 (d : ℤ) (hd : d ∈ early k j x) : F d=((k:ℤ)-1)*atIdx f (t d) := by
    simp only [F,t,ray_early hk hj (by omega) hx (he hd),if_pos hd,neg_mul,
      ← sub_eq_add_neg,diff_eq hk,sub_add_cancel]
  have hx2 (d : ℤ) (hd : d ∈ misses k j x) : |F d| ≤ (k:ℤ)-1 := by
    obtain ⟨hd,hb⟩ := mem_sdiff.mp hd
    rw [show F d=V k f (x+(-((j:ℤ)+1))*d : ℤ) by
      simp only [F,ray_early hk hj (by omega) hx hd,if_neg hb,zero_add]]
    exact V_bound safe.sign hk _
  have hl := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hx2)
  rw [sum_const,nsmul_eq_mul] at hl
  change |∑ d ∈ used k x, F d| ≤ _
  rw [← sum_sdiff he,sum_congr rfl hx1,← mul_sum]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (show (0:ℤ) ≤ k-1 by omega)]
  have he' : ((misses k j x).card:ℤ) = (k:ℤ)-1-(early k j x).card := by
    rw [misses,card_sdiff_of_subset he,Nat.cast_sub hn,ha]
  have ht := mul_le_mul_of_nonneg_left hh (show (0:ℤ) ≤ k-1 by omega)
  simp only [he'] at hl ⊢
  unfold t
  change |∑ d ∈ misses k j x, F d|+_ ≤ _
  linarith only [hl,ht]

lemma probe_early (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 0 < j) (hu : 2*(j+1) ≤ k) :
    -(3*((k:ℤ)-1)*variance k j f)-4*((k:ℤ)-1)*height k j*shortage k j ≤
      bracket k (test k j f) (outer k f) := by
  let T (x : ℤ) := -(2*((k:ℤ)-1)*|contrast k j f x|)-
    4*((k:ℤ)-1)*height k j*(misses k j x).card
  have hq : (0:ℤ) ≤ k-1 := by omega
  have hh : ∀ x ∈ strip k j, T x ≤ ∑ d ∈ used k x, contrast k j f x*
      (outer k f (ray j x d)+V k f (x+(-((j:ℤ)+1))*d : ℤ)) := by
    intro x hx
    have hc := (mem_filter.mp hx).2
    rw [← mul_sum]
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (early_sum safe hk hj hu hc) (abs_nonneg (contrast k j f x))
    have h2 := mul_le_mul_of_nonneg_right (magnitude_bound safe.sign k j x)
      (show 0 ≤ ((k:ℤ)-1)*(misses k j x).card by positivity)
    unfold T
    linarith only [h1,h2]
  have hd := drop_period safe.sign hk (by omega : j ≤ k) (-((j:ℤ)+1)) (outer k f) T hh
  have he : (∑ x ∈ strip k j, |contrast k j f x|)=variance k j f := contrast_tally safe.sign j k
  simp only [T,sum_sub_distrib,sum_neg_distrib,← mul_sum,he] at hd
  linarith only [hd,mul_le_mul_of_nonneg_left (bad_total hk j)
    (show 0 ≤ 4*((k:ℤ)-1)*height k j by positivity)]

end Erdos176.Smooth
