import Erdos176.Center.Cost
import Erdos176.Center.Project
import Erdos176.Center.Trim

/-! Use 22 centered tests and compare them with the energy upper bound at L = 19. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

lemma weight22 (safe : Safe (k^2) k f) (hk : 900 ≤ k) (ho : k%2=1) :
    (22*((k:ℤ)-242)-64*231)*k^2 ≤ 8*weight k 22 f := by
  have hh := sum_le_sum (s:=range 22) (fun j hj =>
    trim safe.sign (by have := mem_range.mp hj;omega : 2*j<k))
  have he : (∑ j ∈ range 22, (j:ℤ))=231 := by decide
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul,← mul_sum,he] at hh
  push_cast at hh
  unfold weight
  linarith only [hh,cost safe hk ho]

lemma all_slots (hk : 1940 ≤ k) (j : ℕ) (hj : j<22) :
    (8*((k:ℤ)+1)+(3*(k:ℤ)+16*j))^2 ≤ 128*((k:ℤ)+1)*height k j := by
  have hx : 1940 ≤ (k:ℤ) := by omega
  have hc : (k:ℤ)-43 ≤ (height k j:ℤ) := by unfold height;omega
  have hh := pow_le_pow_left₀ (by positivity)
    (show 8*((k:ℤ)+1)+(3*(k:ℤ)+16*j) ≤ 11*k+344 by omega) 2
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity)))
  linarith only [hx,mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℤ) k)]

theorem impossible (safe : Safe (k^2) k f) (hk : 1940 ≤ k) (ho : k%2=1) : False := by
  have hl := project safe (by omega) (by omega) (all_slots hk)
  have he := weight22 safe (by omega) ho
  have hu := stability safe (by omega) 19 (by decide) (by omega)
  push_cast at hu
  have hx : 1940 ≤ (k:ℤ) := by omega
  linarith only [hl,he,hu,mul_le_mul_of_nonneg_right hx (sq_nonneg (k:ℤ)),
    (show (0:ℤ)<(k:ℤ)^2 by positivity)]

end Erdos176.Center
