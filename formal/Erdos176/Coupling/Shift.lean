import Erdos176.Coupling.Weight

/-! Link the centered initial correlation to a shifted one before bounding the energy. -/
namespace Erdos176.Coupling
open Finset Four Stability Cycle Center Smooth
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

lemma omitted (safe : Safe (k^2) k f) (hk : 1 ≤ k) (j : ℕ) :
    bracket k (test k 0 f) (zsum k f)+
      ((k:ℤ)-1)*(∑ x ∈ strip k j, magnitude k 0 f x) ≤
    ((k:ℤ)-1)*variance k 0 f+
      ∑ x ∈ strip k j, magnitude k 0 f x*Center.count k f x := by
  let F (x : ℤ) := ((k:ℤ)-1)*magnitude k 0 f x-magnitude k 0 f x*Center.count k f x
  have he := sum_le_sum_of_subset_of_nonneg (f:=F) (sub_core k j) (fun x hx _ => by
    have hh := Restore.read_ceiling safe hk (mem_filter.mp hx).2
    unfold F
    linarith only [mul_le_mul_of_nonneg_left hh (magnitude_nonneg safe.sign k 0 x)])
  simp only [F,sum_sub_distrib,← mul_sum,total_weight] at he
  rw [counted safe.sign hk]
  linarith only [he]

lemma kept (safe : Safe (k^2) k f) (hk : 1 ≤ k) (ho : k%2=1) (hj : 2*j<k) :
    (∑ x ∈ strip k j, magnitude k 0 f x*Center.count k f x) ≤
    bracket k (test k j f) (zsum k f) + 2*j*variance k j f+4*j*budget k f := by
  have he := sum_le_sum (s:=strip k j) fun x hx =>
    (show magnitude k 0 f x*Center.count k f x ≤
      contrast k j f x*readings k j f x+2*j*magnitude k j f x+4*j*Center.count k f x by
      have hh := (mem_filter.mp hx).2
      have ht : 0 ≤ Center.count k f x := sum_nonneg fun _ hd =>
        gain_nonneg safe hk (core_in hh) hd
      linarith only [read_floor safe hk hh (by omega : j ≤ k),
        mul_le_mul_of_nonneg_right (weight_sub safe.sign hj x) ht])
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,total_weight,← mul_sum] at he
  rw [probe_value hk (by omega : j ≤ k)]
  linarith only [he,mul_le_mul_of_nonneg_left (counts_le safe hk ho j)
    (show (0:ℤ) ≤ 4*j by positivity)]

theorem transfer (safe : Safe (k^2) k f) (hk : 1 ≤ k) (ho : k%2=1) (hj : 2*j<k) :
    2*bracket k (test k 0 f) (zsum k f) ≤
    2*bracket k (test k j f) (zsum k f) +
    ((k:ℤ)-1)*variance k 0 f-((k:ℤ)-1-4*j)*variance k j f+
      4*(j:ℤ)^2*((k:ℤ)+1)*(k-1)+8*j*budget k f := by
  have hh := mul_le_mul_of_nonneg_left (weight_floor hj f) (show (0:ℤ) ≤ k-1 by omega)
  linarith only [hh,omitted safe hk j,kept safe hk ho hj]

lemma initial (safe : Safe (k^2) k f) (hk : 3 ≤ k) (ho : k%2=1) :
    bracket k (zsum k f) (ends k f) ≤
    2*bracket k (test k 1 f) (zsum k f) +
    ((k:ℤ)-1)*variance k 0 f-((k:ℤ)-5)*variance k 1 f+
      4*((k:ℤ)+1)*(k-1)+8*budget k f := by
  rw [Smooth.ends,bracket_both (by omega : 1 ≤ k) _ _ (z_flip _ _),Smooth.swap k (zsum k f) (test k 0 f)]
  have he := transfer safe (by omega) ho (by omega : 2*1<k)
  rw [Nat.cast_one] at he
  linarith only [he]

#print axioms transfer

end Erdos176.Coupling
