import Erdos176.Center.Project

/-! Keep a different lower bound for each of the slots in the projection. -/
namespace Erdos176.Odd
open Finset Stability Center
open Four (Safe)
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {i j L : ℕ}

def rate (k j : ℕ) : ℤ := 33*k-90-280*j

lemma rate_eq (hk : 150 ≤ k) (hj : 12*j≤k) :
    (8*((k:ℤ)+1)+((33*(k:ℤ))/10-8-28*j+16*j))^2 ≤
      128*((k:ℤ)+1)*height k j := by
  have hh : 150 ≤ (k:ℤ) := by omega
  have he := pow_le_pow_left₀ (show (0:ℤ)≤10*(8*((k:ℤ)+1)+((33*(k:ℤ))/10-8-28*j+16*j))
    by omega) (show 10*(8*((k:ℤ)+1)+((33*(k:ℤ))/10-8-28*j+16*j)) ≤ 113*k-120*(j:ℤ)
    by omega) 2
  have hp := mul_nonneg (show 0≤1520*(k:ℤ)-14400*j-25600 by omega) (Nat.cast_nonneg (α:=ℤ) j)
  rw [height_int (by omega : 2*j<k)]
  linarith only [he,hp,hh,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℤ) k)]

lemma rate_floor (safe : Safe (k^2) k f) (hk : 150 ≤ k) (hj : 12*j≤k) :
    rate k j*variance k j f ≤ 80*∑ P ∈ field k, test k j f P*zsum k f P := by
  have he := test_floor safe (by omega) (by omega) (rate_eq hk hj)
  have hh : rate k j ≤ 10*((33*(k:ℤ))/10-8-28*j) := by unfold rate;omega
  linarith only [he,mul_le_mul_of_nonneg_right hh (var_pos safe.sign k j)]

lemma rate_proj (safe : Safe (k^2) k f) (hk : 150 ≤ k) (hl : ∀ j<L, 12*j≤k) :
    (∑ j ∈ range L, rate k j*variance k j f) ≤
      80*∑ P ∈ field k, proj k L f P*zsum k f P := by
  have hh := sum_le_sum (s:=range L) (fun j hj => rate_floor safe hk (hl j (mem_range.mp hj)))
  simp only [← mul_sum] at hh
  simp only [proj,sum_mul]
  rw [sum_comm (s:=field k)]
  exact hh

def coeff (k a j : ℕ) : ℤ := a*(k:ℤ)*rate k j-160*((k:ℤ)-1)^2

lemma rate_limit (safe : Safe (k^2) k f) (hk : 150 ≤ k)
    (hl : ∀ j<L, 12*j≤k) (a : ℕ) :
    (∑ j ∈ range L, coeff k a j*variance k j f) ≤ 20*(a:ℤ)^2*(k:ℤ)^2*budget k f := by
  have hh := mul_le_mul_of_nonneg_left (rate_proj safe hk hl)
    (show (0:ℤ)≤a*(k:ℤ) by positivity)
  have hL : 2*L≤k+1 := by
    by_cases h : L=0
    · omega
    have := hl (L-1) (by omega)
    omega
  have he := proj_sq safe (by omega) hL
  have hsq (P : ℤ × ℤ) (_ : P ∈ field k) :
      0 ≤ (a:ℤ)^2*k^2*zsum k f P^2+16*proj k L f P^2-8*a*k*(proj k L f P*zsum k f P) := by
    linarith only [sq_nonneg ((a:ℤ)*k*zsum k f P-4*proj k L f P)]
  have hu := sum_nonneg hsq
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,energy (by omega)] at hu
  simp only [coeff,sub_mul,mul_assoc, sum_sub_distrib,← mul_sum]
  unfold weight at he
  linarith only [hu,hh,he]

end Erdos176.Odd
