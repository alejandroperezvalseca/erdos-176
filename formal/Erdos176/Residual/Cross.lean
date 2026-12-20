import Erdos176.Residual.Field

/-!
A raw slot is nonpositively correlated with every centered test at a
different slot. At its own slot the price is exactly q times the variance.
-/
namespace Erdos176.Residual
open Finset Four Stability Cycle Center
variable {k h i j L M : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

lemma off_row (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    {x : ℤ} (hx : core k j x) (hj : j ≤ k) (hi : i ≤ k) (hne : i ≠ j) :
    (∑ d ∈ used k x, contrast k j f x * raw i f (ray j x d)) ≤ 0 := by
  have he (d : ℤ) : raw i f (ray j x d) = atIdx f (x+((i:ℤ)-j)*d) := by
    unfold raw
    congr 1
    simp only [idx,ray]
    ring
  have hu := abs_le.mp (row_balance safe hk hx hj (s:=(i:ℤ)-j) (by omega)
    (by omega) (by omega))
  simp only [he,← mul_sum,sum_used hk (core_in hx),mul_zero,add_zero,contrast_eq safe.sign]
  rw [← mul_sub]
  have hp := magnitude_nonneg safe.sign k j x
  rcases at_sign safe.sign x with h|h
  · rw [h,one_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hu.2)
  · rw [h,neg_one_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (by omega)

lemma test_off (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hj : j ≤ k) (hi : i ≤ k) (hne : i ≠ j) :
    (∑ P ∈ field k, test k j f P * raw i f P) ≤ 0 := by
  rw [sum_lift hk hj]
  exact sum_nonpos (fun b hb => sum_nonpos (fun r hr =>
    off_row safe hk (cell_core (mem_range.mp hb) (mem_range.mp hr)) hj hi hne))

lemma test_on (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : j ≤ k) :
    (∑ P ∈ field k, test k j f P * raw j f P) = ((k:ℤ)-1)*variance k j f := by
  rw [sum_lift hk hj,variance,mul_sum]
  apply sum_congr rfl
  intro b hb
  have hb' := mem_range.mp hb
  rw [← mag_sum j f hb',mul_sum]
  apply sum_congr rfl
  intro r hr
  have hx := cell_core hb' (mem_range.mp hr)
  have he (x : ℤ) : contrast k j f x * atIdx f x = magnitude k j f x := by
    rw [contrast_eq safe.sign]
    rcases at_sign safe.sign x with h|h <;> rw [h] <;> ring
  simp only [raw,idx_ray,he,sum_const,nsmul_eq_mul,card_used hk (core_in hx)]

lemma test_pair (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hij : i+j < k) :
    (∑ P ∈ field k, test k j f P * pair k i f P) ≤
      if i=j then ((k:ℤ)-1)*variance k j f else 0 := by
  simp only [pair,mul_add,sum_add_distrib]
  have hh := test_off safe hk (j:=j) (i:=k-i) (by omega) (by omega) (by omega)
  split_ifs with h
  · subst i
    rw [test_on safe hk (by omega)]
    exact add_le_of_nonpos_right hh
  · exact add_nonpos (test_off safe hk (by omega) (by omega) h) hh

end Erdos176.Residual
