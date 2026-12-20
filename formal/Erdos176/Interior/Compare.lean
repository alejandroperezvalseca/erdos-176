import Erdos176.Center.Bound

/-!
Project the sum of the tests with one fixed coefficient, but use the
individual lower estimate for the correlation in each strip.
-/
namespace Erdos176.Interior
open Finset Four Stability Cycle Grid Cap Center
variable {k h j : ℕ} {f : ℕ → ℤ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 650000

variable {M L : ℕ} {r a b d z : ℤ}

lemma floor_sum (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hm : 2*M ≤ k+1)
    (w : ℕ → ℤ)
    (hw : ∀ j<M, (8*((k:ℤ)+1)+(w j+16*j))^2 ≤ 128*((k:ℤ)+1)*height k j) :
    (∑ j ∈ range M, w j*variance k j f) ≤ 8*∑ P ∈ field k, proj k M f P*zsum k f P := by
  have hh := sum_le_sum (s:=range M) (fun j hj =>
    test_floor safe hk (by have := mem_range.mp hj;omega) (hw j (mem_range.mp hj)))
  simp only [← mul_sum] at hh
  simp only [proj,sum_mul]
  rw [sum_comm (s:=field k)]
  exact hh

lemma variable_projection (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hm : 2*M ≤ k+1)
    (w : ℕ → ℤ)
    (hw : ∀ j<M, (8*((k:ℤ)+1)+(w j+16*j))^2 ≤ 128*((k:ℤ)+1)*height k j) :
    (∑ j ∈ range M, (6*w j-9*k)*variance k j f) ≤ 128*(k:ℤ)*budget k f := by
  have hs : ((k:ℤ)-1)^2 ≤ (k:ℤ)^2 := by linarith
  have hn : 0 ≤ weight k M f := sum_nonneg (fun _ _ => var_pos safe.sign _ _)
  have he := (proj_sq safe hk hm).trans (mul_le_mul_of_nonneg_right hs hn)
  have hh := mul_le_mul_of_nonneg_left (floor_sum safe hk hm w hw) (Nat.cast_nonneg (α:=ℤ) k)
  have hsq (P : ℤ × ℤ) (_ : P ∈ field k) :
      0 ≤ 64*(k:ℤ)^2*zsum k f P^2+9*proj k M f P^2-48*k*(proj k M f P*zsum k f P) := by
    linarith only [sq_nonneg (8*k*zsum k f P-3*proj k M f P)]
  have hu := sum_nonneg hsq
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,energy hk] at hu
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<k by omega)
  simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
  unfold weight at he
  linarith only [hu,hh,he]

lemma slot_bounds (hm : 2*M ≤ k+1)
    (hz : 22*((k:ℤ))*(8+z)+(8+z)^2+128 ≤ 7*(k:ℤ)^2)
    (hx : 144*(M:ℤ)+256 ≤ 8*k+24*(8+z)) (j : ℕ) (hj : j<M) :
    (8*((k:ℤ)+1)+((3*(k:ℤ)+z-28*j)+16*j))^2 ≤ 128*((k:ℤ)+1)*height k j := by
  rw [height_int (by omega : 2*j<k)]
  have ht := mul_nonneg (Nat.cast_nonneg (α:=ℤ) j)
    (show (0:ℤ) ≤ 8*k+24*(8+z)-256-144*j by omega)
  linarith only [ht,hz]

def polynomial (k M : ℕ) (r a b z : ℤ) :=
  (M:ℤ)*(9*k+6*z)*(r*k-a) -
  ((9*k+6*z)*b+168*(r*k-a))*(∑ j ∈ range M, (j:ℤ)) +
  168*b*(∑ j ∈ range M, (j:ℤ)^2)

lemma expand (k M : ℕ) (r a b z : ℤ) :
    (∑ j ∈ range M, (6*(3*(k:ℤ)+z-28*j)-9*k)*((r*(k:ℤ)-a-b*j)*k^2)) =
    polynomial k M r a b z * k^2 := by
  have he (j : ℕ) :
      (6*(3*(k:ℤ)+z-28*j)-9*k)*((r*(k:ℤ)-a-b*j)*k^2) =
      ((9*k+6*z)*(r*k-a)-((9*k+6*z)*b+168*(r*k-a))*j+168*b*(j:ℤ)^2)*k^2 := by ring
  simp_rw [he]
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum,← mul_sum,polynomial]
  ring

theorem impossible (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hm : 2*M ≤ k+1)
    (hl : 0 < L) (hl' : 2*L ≤ k+1) (hd : 0 ≤ d)
    (hz : 22*(k:ℤ)*(8+z)+(8+z)^2+128 ≤ 7*(k:ℤ)^2)
    (hx : 144*(M:ℤ)+256 ≤ 8*k+24*(8+z))
    (hf : 168*(M:ℤ) ≤ 9*k+6*z)
    (hv : ∀ j<M, (r*(k:ℤ)-a-b*j)*k^2 ≤ d*variance k j f)
    (hc : 128*d*k*(16*L*(L-1:ℤ)+3*(k-1:ℤ)) < 3*L*polynomial k M r a b z) : False := by
  let w (j : ℕ) := 3*(k:ℤ)+z-28*j
  have hp := variable_projection safe hk hm w (slot_bounds hm hz hx)
  have hq := sum_le_sum (s:=range M) (fun j hj =>
    mul_le_mul_of_nonneg_left (hv j (mem_range.mp hj))
      (show 0 ≤ 6*w j-9*k by unfold w; have := mem_range.mp hj; omega))
  have he (j : ℕ) : (6*w j-9*k)*(d*variance k j f)=d*((6*w j-9*k)*variance k j f) := by ring
  simp_rw [he] at hq
  rw [← mul_sum] at hq
  have hr := hq.trans (mul_le_mul_of_nonneg_left hp hd)
  dsimp only [w] at hr
  rw [expand] at hr
  have hb := mul_le_mul_of_nonneg_left (stability safe hk L hl hl')
    (show 0 ≤ 128*d*k by positivity)
  have ha := mul_le_mul_of_nonneg_left hr (show 0 ≤ (3:ℤ)*L by positivity)
  linarith only [ha,hb,mul_lt_mul_of_pos_right hc (show 0 < (k:ℤ)^2 by positivity)]

end Erdos176.Interior
