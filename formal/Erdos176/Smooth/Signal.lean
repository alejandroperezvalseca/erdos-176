import Erdos176.Smooth.Early
import Erdos176.Smooth.Late
import Erdos176.Smooth.Expansion
import Erdos176.Mirror.Weight

/-! Read a smoothed window against one or several centered tests. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {u v w : ℕ → ℤ} {A : ℤ}

def drop (k j : ℕ) : ℤ := 16*height k j*shortage k j

def dot (k j : ℕ) (w : ℕ → ℤ) (f : ℕ → ℤ) : ℤ :=
  (3*w j-88)*variance k j f-drop k j

lemma beyond_loss (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 0 < j) (hm : 2*(j+1) ≤ k) :
    -(8*((k:ℤ)-1)*variance k j f)-4*((k:ℤ)-1)*height k j*shortage k j ≤
      bracket k (test k j f) (beyond k f) := by
  have he := probe_early safe hk hj hm
  have hl := probe_late safe hk hj (by omega)
  simp only [bracket,beyond,both,mul_add,sum_add_distrib] at he hl ⊢
  linarith only [he,hl]

lemma signal (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 0 < j) (hm : 2*(j+1) ≤ k)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A)
    (hw : w j*variance k j f ≤ 8*bracket k (test k j f) (zsum k f)) :
    A*((k:ℤ)-1)*dot k j w f ≤ 4*bracket k (test k j f) (probe k L u A f) := by
  have ha' : 0 ≤ A := ha ▸ sum_nonneg (fun _ _ => hu _)
  have hq : (0:ℤ) ≤ k-1 := by omega
  have he := mul_le_mul_of_nonneg_left (ends_loss safe hk hj (by omega)) ha'
  have hl := mul_le_mul_of_nonneg_left (beyond_loss safe hk hj hm) ha'
  have hh := (abs_le.mp (test_potential safe.sign hk (by omega : j ≤ k) hu ha)).2
  have ht := mul_le_mul_of_nonneg_left hw (mul_nonneg ha' hq)
  have hmix : bracket k (test k j f) (probe k L u A f) =
      6*A*((k:ℤ)-1)*bracket k (test k j f) (zsum k f)-
      4*A*bracket k (test k j f) (ends k f)+A*bracket k (test k j f) (beyond k f)-
      3*bracket k (test k j f) (potential k L u f) := by
    simp only [bracket,probe,mixture,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun P _ => by ring
  rw [hmix,dot,drop]
  linarith only [he,hl,hh,ht]

lemma weighted (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hm : 2*M ≤ k)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A)
    (hv : ∀ i, 0 ≤ v i) (hz : v 0=0)
    (hw : ∀ j<M, 0<j → w j*variance k j f ≤ 8*bracket k (test k j f) (zsum k f)) :
    A*((k:ℤ)-1)*(∑ j ∈ range M, v j*dot k j w f) ≤
      2*bracket k (Mirror.both k M v f) (probe k L u A f) := by
  change _ ≤ 2*bracket k (both k (Mirror.linear k M v f)) _
  rw [both_bracket hk _ _ (probe_flip k L u A f),← mul_assoc (2:ℤ) 2,show (2:ℤ)*2=4 by decide]
  simp only [bracket,Mirror.linear,sum_mul]
  rw [sum_comm (s:=field k),mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  simp only [mul_assoc,← mul_sum]
  by_cases h : j=0
  · simp [h,hz]
  have hs := signal safe hk (by omega : 0<j) (by omega) hu ha (hw j hj (by omega))
  unfold bracket at hs
  linarith only [mul_le_mul_of_nonneg_left hs (hv j)]

end Erdos176.Smooth
