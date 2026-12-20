import Erdos176.Center.Squares
import Erdos176.Cap.Combined

/-! Apply the previous truncated count before replacing column variances by an energy bound. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

open Cap Grid
variable {h : ℕ}

lemma price (safe : Safe (k^2) k f) (hk : 7 ≤ k) (hp : k+1=2*h) :
    (3*(k:ℤ)-5)*bill k (model k h f) f ≤ 4*variance k 0 f := by
  have hh := sum_le_sum (s:=range (k+1)) (fun i hi =>
    price_column safe hk hp i (mem_range.mp hi))
  rw [← mul_sum,← mul_sum,sum_range_cycle] at hh
  rw [bill,var_zero k (by omega)]
  linarith only [hh]

lemma cost (safe : Safe (k^2) k f) (hk : 900 ≤ k) (ho : k%2=1) :
    ((k:ℤ)-242)*k^2 ≤ 8*variance k 0 f := by
  let h := (k+1)/2
  have hp : k+1=2*h := by unfold h;omega
  have hx : 900 ≤ (k:ℤ) := by omega
  have h1 : (k:ℤ)^2-240*k-25 ≤ 6*bill k (model k h f) f →
      ((k:ℤ)-242)*k^2 ≤ 8*variance k 0 f := by
    intro hh
    have hu := price safe (by omega) hp
    have hl := mul_le_mul_of_nonneg_left hh (show 0≤3*(k:ℤ)-5 by omega)
    linarith only [hu,hl,hx,sq_nonneg (k:ℤ)]
  by_cases he : h%2=0
  · apply h1
    have hh := even_bill safe (by omega) hp (model_binary k h f) (model_anti hp f) he
    linarith only [hx,hh]
  by_cases hd : 3 ∣ k+1
  · exact (divisor_impossible safe (by omega) ho 3 (by decide) (by decide) hd (by omega)).elim
  have hc : Nat.Coprime 3 (k+1) := Nat.prime_three.coprime_iff_not_dvd.mpr hd
  rcases odd_bill safe (by omega) hp (model_binary k h f) (model_anti hp f) (by omega) hc with hh|hh
  · exact h1 hh
  · have hl := mul_le_mul_of_nonneg_left hh (show 0≤(k:ℤ)-1 by omega)
    have hu := distance_loss safe (by omega) hp
    rw [← var_zero k (by omega)] at hu
    have hp' : (k:ℤ)+1=2*h := by omega
    linarith only [hl,hu,hp',hx,mul_le_mul_of_nonneg_right hx (show 0 ≤ (k:ℤ) by omega)]

end Erdos176.Center
