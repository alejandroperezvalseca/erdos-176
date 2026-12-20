import Erdos176.Cycle.Joint
import Erdos176.Stability.Contradiction
import Mathlib.Data.Nat.Prime.Basic

/-! A fixed interval of 104 slots excludes all remaining sufficiently large lengths. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


lemma budget_lower (safe : Safe (k^2) k f) (hk : 900 ≤ k) (ho : k%2=1) :
    ((k:ℤ)-1)*(k^2-76*k-5:ℤ) ≤ 52*(budget k f + 2*(k+1:ℤ)) := by
  by_cases hd : 3 ∣ k+1
  · exact (divisor_impossible safe (by omega) ho 3 (by decide) (by decide) hd (by omega)).elim
  have hc : Nat.Coprime 3 (k+1) := Nat.prime_three.coprime_iff_not_dvd.mpr hd
  let h := (k+1)/2
  have hp : k+1=2*h := by unfold h; omega
  have hu := distance_lower safe (by omega) ho hp hc (model k h f) (model_binary k h f)
    (model_anti hp f)
  have he := distance_loss safe (by omega) hp
  have hl := loss_total safe.sign (by omega) ho
  have hh : 2*(h:ℤ) = k+1 := by omega
  linarith only [mul_le_mul_of_nonneg_left hu (show (0:ℤ)≤k-1 by omega),he,hl,hh]

theorem no_joint (safe : Safe (k^2) k f) (hk : 57284 ≤ k) (ho : k%2=1) : False := by
  have hl := budget_lower safe (by omega) ho
  have hu := stability safe (by omega) 104 (by decide) (by omega)
  push_cast at hu
  have hx : 57284 ≤ (k:ℤ) := by omega
  have hy : (198:ℤ)*k+594 < (k:ℤ)^2 := by nlinarith
  linarith only [hl,hu,hy,mul_le_mul_of_nonneg_right hx (sq_nonneg (k:ℤ))]


end Erdos176.Cycle
