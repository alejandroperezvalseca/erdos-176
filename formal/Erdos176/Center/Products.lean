import Erdos176.Center.Lift
import Erdos176.Center.Mobile
import Erdos176.Center.Periodic

/-! Three scalar products on the directed progressions. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {i j : ℕ} {x w : ℤ}

lemma test_floor (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : j≤k)
    (hw : (8*((k:ℤ)+1)+(w+16*j))^2 ≤ 128*((k:ℤ)+1)*height k j) :
    w*variance k j f ≤ 8*∑ P ∈ field k, test k j f P*zsum k f P := by
  rw [sum_lift hk hj]
  have hh := sum_le_sum (s:=range (k+1)) (fun _ hb =>
    col_floor safe hk hj (mem_range.mp hb) hw)
  simp only [← mul_sum,readings] at hh
  simpa only [variance,← mul_sum,ray,zsum] using hh

lemma card_used (hk : 1 ≤ k) (hx : inside k x) :
    ((used k x).card:ℤ)=(k:ℤ)-1 := by
  rw [used,card_erase_of_mem (zero_step hk hx),steps,card_image_of_injOn (step_inj k x),card_range]
  omega

lemma test_diag (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : j≤k) :
    (∑ P ∈ field k, test k j f P^2)=((k:ℤ)-1)*(height k j:ℤ)*variance k j f := by
  simp only [sq]
  rw [sum_lift hk hj,variance,mul_sum]
  apply sum_congr rfl
  intro b hb
  have hb' := mem_range.mp hb
  rw [mul_assoc,← contrast_sq safe.sign j hb',mul_sum]
  apply sum_congr rfl
  intro r hr
  have hx := cell_core hb' (mem_range.mp hr)
  have he (d : ℤ) (hd : d ∈ used k (cell k j b r)) :
      contrast k j f (cell k j b r)*test k j f (ray j (cell k j b r) d) =
      contrast k j f (cell k j b r)^2 := by
    rw [ray_test hk hx hj hd le_rfl,sub_self,zero_mul,sub_zero,sq]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_used hk (core_in hx)]

lemma test_cross (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : j≤k) (hi : i<j) :
    (∑ P ∈ field k, test k j f P * test k i f P) ≤
    (height k i:ℤ)*variance k j f := by
  rw [sum_lift hk hj,variance,mul_sum]
  refine sum_le_sum (fun b hb => ?_)
  refine le_trans (le_of_eq ?_) (col_cross safe hk hj hi (mem_range.mp hb))
  refine sum_congr rfl (fun r hr => sum_congr rfl (fun d hd => ?_))
  rw [ray_test hk (cell_core (mem_range.mp hb) (mem_range.mp hr)) hj hd hi.le]

end Erdos176.Center
