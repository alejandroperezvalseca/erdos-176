import Erdos176.Smooth.NarrowPeriod

/-! The two mixed terms in the endpoint and outer tests. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

lemma near_ends (safe : Safe (k^2) k f) (hk : 1 ≤ k) :
    -(5*((k:ℤ)-1)*variance k 0 f) ≤ bracket k (outer k f) (test k 0 f) := by
  let H : Vector := fun P => contrast k 0 f P.1
  have he : bracket k (outer k f) (test k 0 f) = bracket k (outer k f) H := by
    rw [outer_lift hk,outer_lift hk]
    refine sum_congr rfl fun x hx => sum_congr rfl fun d hd => ?_
    have hc := (mem_filter.mp hx).2
    have hu := core_between hc ((narrowed_mem hk hc).mp hd).2 (s:=1) (by omega) (by omega)
    rw [one_mul] at hu
    rw [base_point hk (narrow_field hk hc hd).1,if_pos hu]
  rw [he]
  have hv (P : ℤ × ℤ) : |H P| ≤ 2*((k:ℤ)-1) := by
    have hh := magnitude_bound safe.sign k 0 P.1
    rw [height_int (by omega : 2*0<k)] at hh
    simpa only [H,Nat.cast_zero,mul_zero,sub_zero] using hh
  have hh := advance_cross safe.sign hk H hv
  unfold H at hh ⊢
  linarith only [hh,full_lower safe hk]

lemma far_ends (hs : Period.Signs f) (hk : 1 ≤ k) :
    bracket k (outer k f) (fun P => test k 0 f (flipped k P)) = -(((k:ℤ)-1)*variance k 0 f) := by
  rw [outer_lift hk,← core_norm hs hk,← sum_neg_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hc := (mem_filter.mp hx).2
  have he (d : ℤ) (hd : d ∈ narrowed k x) :
      test k 0 f (flipped k (x+d,d))=contrast k 0 f (x+((k:ℤ)+1)*d) := by
    have hh := (narrowed_mem hk hc).mp hd
    rw [base_point hk (flipped_in hk (narrow_field hk hc hd).1),
      show (flipped k (x+d,d)).1=x+((k:ℤ)+1)*d by unfold flipped;dsimp;ring,if_pos hh.2]
  rw [← mul_sum,sum_congr rfl he]
  obtain ⟨b,hb,r,hr,rfl⟩ := core_cell hc
  rw [narrow_sum hk (mem_range.mp hb) (mem_range.mp hr)]
  simp only [← cells_step,contrast_sum 0 f (mem_range.mp hb),mul_zero,add_zero,zero_sub,mul_neg,sq]

lemma end_cross (safe : Safe (k^2) k f) (hk : 1 ≤ k) :
    -(12*((k:ℤ)-1)*variance k 0 f) ≤ bracket k (beyond k f) (ends k f) := by
  rw [beyond,both_bracket hk _ (ends k f) (both_flip _ _)]
  have he : bracket k (outer k f) (ends k f) =
      bracket k (outer k f) (test k 0 f) +
      bracket k (outer k f) (fun P => test k 0 f (flipped k P)) := by
    simp only [ends,both,bracket,mul_add,sum_add_distrib]
  rw [he,far_ends safe.sign hk]
  linarith only [near_ends safe hk]

end Erdos176.Smooth
