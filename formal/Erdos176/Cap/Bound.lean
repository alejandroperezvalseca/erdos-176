import Erdos176.Cap.Combined

/-! A contradiction for every odd length from 5769 on, with a slightly earlier start for lengths congruent to three modulo four. -/
namespace Erdos176.Cap
open Finset Four Stability Cycle Grid
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


theorem no_three (safe : Safe (k^2) k f) (hk : 5597 ≤ k) (hm : k%4=3) : False := by
  let h := (k+1)/2
  have hp : k+1=2*h := by unfold h;omega
  have hl := first_budget safe (by omega) (by omega) hp
    (even_bill safe (by omega) hp (model_binary k h f) (model_anti hp f) (by omega))
  have hu := stability safe (by omega) 32 (by decide) (by omega)
  push_cast at hu
  have hx : 5597 ≤ (k:ℤ) := by omega
  linarith only [hl,hu,hx,mul_le_mul_of_nonneg_right hx (sq_nonneg (k:ℤ))]

theorem no_one (safe : Safe (k^2) k f) (hk : 5769 ≤ k) (hm : k%4=1) : False := by
  let h := (k+1)/2
  have hp : k+1=2*h := by unfold h;omega
  have ho : k%2=1 := by omega
  by_cases hd : 3 ∣ k+1
  · exact (divisor_impossible safe (by omega) ho 3 (by decide) (by decide) hd (by omega)).elim
  have hc : Nat.Coprime 3 (k+1) := Nat.prime_three.coprime_iff_not_dvd.mpr hd
  have hx : 5769 ≤ (k:ℤ) := by omega
  rcases odd_bill safe (by omega) hp (model_binary k h f) (model_anti hp f) (by omega) hc with hh|hh
  · have hl := first_budget safe (by omega) ho hp hh
    have hu := stability safe (by omega) 33 (by decide) (by omega)
    push_cast at hu
    linarith only [hl,hu,hx,sq_nonneg (k:ℤ),mul_le_mul_of_nonneg_right hx (sq_nonneg (k:ℤ))]
  · have hl := second_budget safe (by omega) ho hp hh
    have hu := stability safe (by omega) 32 (by decide) (by omega)
    push_cast at hu
    linarith only [hl,hu,hx,sq_nonneg (k:ℤ),mul_le_mul_of_nonneg_right hx (sq_nonneg (k:ℤ))]


end Erdos176.Cap
