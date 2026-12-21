import Erdos176.Layers.Credit
import Erdos176.Layers.Forward
import Erdos176.Layers.Later

/-! A lower bound on the correlation with the probe. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {u v : ℕ → ℤ} {A : ℤ}

def signalValue (k M j : ℕ) (f : ℕ → ℤ) :=
  3*reading k j f-48*variance k j f-drop k j+24*past k M j f+credit k M j f

lemma signal (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 0 < j) (hm : 2*(j+1) ≤ k)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A) :
    A*((k:ℤ)-1)*signalValue k M j f ≤ 4*bracket k (test k j f) (Coupling.probe k L u A f) := by
  have ha' : 0 ≤ A := ha ▸ sum_nonneg (fun _ _ => hu _)
  have he := mul_le_mul_of_nonneg_left (at_ends safe hk hj (by omega)) ha'
  have hl := mul_le_mul_of_nonneg_left (beyond_bound safe hk hj hm) ha'
  have hh := (abs_le.mp (test_potential safe.sign hk (by omega : j ≤ k) hu ha)).2
  have hmix : bracket k (test k j f) (Coupling.probe k L u A f) =
      6*A*((k:ℤ)-1)*bracket k (test k j f) (zsum k f)-
      3*A*bracket k (test k j f) (ends k f)+A*bracket k (test k j f) (beyond k f)-
      3*bracket k (test k j f) (potential k L u f) := by
    simp only [bracket,Coupling.probe,Coupling.mixture,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun P _ => by ring
  rw [hmix,signalValue,credit,reserve,drop]
  linarith only [he,hl,hh]

lemma weighted (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hm : 2*M ≤ k)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A)
    (hv : ∀ i, 0 ≤ v i) (hz : v 0=0) :
    A*((k:ℤ)-1)*(∑ j ∈ range M, v j*signalValue k M j f) ≤
      2*bracket k (Mirror.both k M v f) (Coupling.probe k L u A f) := by
  change _ ≤ 2*bracket k (Smooth.both k (Mirror.linear k M v f)) _
  rw [both_bracket hk _ _ (Coupling.probe_flip k L u A f),← mul_assoc (2:ℤ) 2,show (2:ℤ)*2=4 by decide]
  simp only [bracket,Mirror.linear,sum_mul]
  rw [sum_comm (s:=field k),mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  simp only [mul_assoc,← mul_sum]
  by_cases h : j=0
  · simp [h,hz]
  have hs := signal safe hk (by omega : 0<j) (by omega) hu ha (M:=M)
  unfold bracket at hs
  linarith only [mul_le_mul_of_nonneg_left hs (hv j)]

end Erdos176.Layers
