import Erdos176.Smooth.Exterior

/-! The difference of consecutive window sums measures a full column variance. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

lemma at_base (hk : 1 ≤ k) (f : ℕ → ℤ) (H : Vector) :
    bracket k (test k 0 f) H =
      ∑ x ∈ (square k).filter (fun x => core k 0 x),
        ∑ d ∈ used k x, contrast k 0 f x*H (x,d) := by
  rw [bracket,sum_lift hk (Nat.zero_le k),cells]
  simp only [ray,Nat.cast_zero,zero_mul,sub_zero]

lemma core_norm (hs : Period.Signs f) (hk : 1 ≤ k) :
    (∑ x ∈ (square k).filter (fun x => core k 0 x), contrast k 0 f x ^ 2) =
      ((k:ℤ)-1)*variance k 0 f := by
  rw [cells,variance,mul_sum]
  exact sum_congr rfl fun b hb => by
    rw [contrast_sq hs 0 (mem_range.mp hb),height_int (by omega : 2*0<k)]
    simp

lemma narrow_diff (hk : 1 ≤ k) (hx : core k 0 x) (f : ℕ → ℤ) :
    (∑ d ∈ narrowed k x, (window k f x d-window k f (x+d) d)) = contrast k 0 f x := by
  obtain ⟨b,hb,r,hr,rfl⟩ := core_cell hx
  have he (z e : ℤ) : window k f z e-window k f (z+e) e =
      atIdx f z-atIdx f (z+((k:ℤ)+1)*e) := by linarith only [window_move k f z e]
  rw [narrow_sum hk (mem_range.mp hb) (mem_range.mp hr)]
  simp only [he,add_zero,sub_self,sub_zero,← cells_step,sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul,contrast,cell_index (mem_range.mp hb),Center.column]

lemma narrow_compare (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hx : core k 0 x) :
    (contrast k 0 f x)^2 ≤
      (∑ d ∈ used k x, contrast k 0 f x*zsum k f (x,d))-
      (∑ d ∈ narrowed k x, contrast k 0 f x*zsum k f (x+d,d)) := by
  have hh : (∑ d ∈ narrowed k x, contrast k 0 f x*zsum k f (x,d)) ≤
      ∑ d ∈ used k x, contrast k 0 f x*zsum k f (x,d) := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro d hd _
    obtain ⟨hn,hs⟩ := mem_erase.mp hd
    have hu := gain_nonneg safe hk (core_in hx) hs
    rw [Center.gain,if_neg hn] at hu
    rw [contrast_eq safe.sign]
    change atIdx f x*magnitude k 0 f x*window k f x d ≥ 0
    rw [mul_right_comm]
    exact mul_nonneg hu (magnitude_nonneg safe.sign _ _ _)
  apply le_trans _ (sub_le_sub hh le_rfl)
  rw [← sum_sub_distrib]
  simp only [zsum,← mul_sub,← mul_sum,narrow_diff hk hx,sq,le_refl]

lemma outer_gain (safe : Safe (k^2) k f) (hk : 1 ≤ k) :
    2*((k:ℤ)-1)*variance k 0 f ≤
      bracket k (zsum k f) (ends k f)-bracket k (zsum k f) (beyond k f) := by
  have hh := sum_le_sum (s:=(square k).filter (fun x => core k 0 x))
    (fun _ hx => narrow_compare safe hk (mem_filter.mp hx).2)
  rw [core_norm safe.sign hk,sum_sub_distrib,← at_base hk f (zsum k f),← outer_lift hk f (zsum k f)] at hh
  rw [ends,beyond,bracket_both hk _ _ (z_flip _ _),bracket_both hk _ _ (z_flip _ _),
    swap _ (zsum k f) _,swap _ (zsum k f) _]
  linarith only [hh]

lemma outer_sq (hs : Period.Signs f) (hk : 1 ≤ k) :
    bracket k (outer k f) (outer k f) = ((k:ℤ)-2)*((k:ℤ)-1)*variance k 0 f := by
  rw [outer_lift hk]
  have hh (x : ℤ) (hx : x ∈ (square k).filter (fun x => core k 0 x)) :
      (∑ d ∈ narrowed k x, contrast k 0 f x*outer k f (x+d,d)) =
        ((k:ℤ)-2)*contrast k 0 f x ^ 2 := by
    have hc := (mem_filter.mp hx).2
    have he (d : ℤ) (hd : d ∈ narrowed k x) :
        contrast k 0 f x*outer k f (x+d,d) = (contrast k 0 f x)^2 := by
      rw [outer,if_pos (narrow_field hk hc hd).2,sq]
      simp
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,narrowed_size hk hc]
  rw [sum_congr rfl hh,← mul_sum,core_norm hs hk,mul_assoc]

lemma beyond_sq (hs : Period.Signs f) (hk : 1 ≤ k) :
    bracket k (beyond k f) (beyond k f) ≤ 4*((k:ℤ)-2)*((k:ℤ)-1)*variance k 0 f := by
  have he := outer_sq hs hk
  unfold bracket at he
  simp only [← sq] at he
  exact (both_upper hk (outer k f)).trans (by rw [he]; exact le_of_eq (by ring))

end Erdos176.Smooth
