import Erdos176.Center.Signal

/-! Carry the lower bound along the first several slots using balanced rows. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {i j b : ℕ} {x w : ℤ}

lemma read_floor (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hx : core k j x) (hj : j≤k) :
    magnitude k j f x*count k f x-2*(j:ℤ)*magnitude k j f x ≤
      contrast k j f x*readings k j f x := by
  have hh := abs_le.mp (readings_bound safe hk hx hj)
  have he : count k f x-2*(j:ℤ) ≤ atIdx f x*readings k j f x := by
    rw [count_eq hk (core_in hx)]
    rcases at_sign safe.sign x with h|h <;> rw [h] <;> linarith
  rw [contrast_eq safe.sign]
  linarith only [mul_le_mul_of_nonneg_left he (magnitude_nonneg safe.sign k j x)]

lemma col_floor (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : j≤k) (hb : b<k+1)
    (hw : (8*((k:ℤ)+1)+(w+16*j))^2 ≤ 128*((k:ℤ)+1)*height k j) :
    w*spread k j f b ≤ 8*∑ r ∈ range (height k j),
      contrast k j f (cell k j b r)*readings k j f (cell k j b r) := by
  have he := bias_bound _ _ _ _ _ (column_bound safe.sign k j b)
    (pair_total safe hk j hb) (bias_sum safe hk j hb) _ hw
  change (w+16*j)*spread k j f b ≤ _ at he
  have hh := sum_le_sum (s:=range (height k j)) (fun _ hr =>
    read_floor safe hk (cell_core hb (mem_range.mp hr)) hj)
  rw [sum_sub_distrib,← mul_sum,mag_sum j f hb] at hh
  linarith only [he,hh]

end Erdos176.Center
