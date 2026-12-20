import Erdos176.Residual.Divisor

/-!
For k congruent to one modulo four the two lengths between 542 and 551
are covered by the divisors 3 and 5 respectively.
-/
namespace Erdos176.Residual
open Finset Four Stability Cycle Center
variable {k h i j L M : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def short_divisor (k : ℕ) : Prop :=
  (182 ≤ k ∧ 3 ∣ k+1) ∨ (248 ≤ k ∧ 5 ∣ k+1) ∨
  (320 ≤ k ∧ 7 ∣ k+1) ∨ (490 ≤ k ∧ 11 ∣ k+1)

theorem by_short_divisor (safe : Safe (k^2) k f) (hd : short_divisor k) : False := by
  rcases hd with h3|h5|h7|h11
  · exact divisor3 safe h3.1 h3.2
  · exact divisor5 safe h5.1 h5.2
  · exact divisor7 safe h7.1 h7.2
  · exact divisor11 safe h11.1 h11.2

theorem three (safe : Safe (k^2) k f) (hk : 488 ≤ k) (hm : k%4=3) : False :=
  even_half safe hk (h:=(k+1)/2) (by omega) (by omega)

theorem one (safe : Safe (k^2) k f) (hk : 542 ≤ k) (hm : k%4=1) : False := by
  by_cases hk' : 552 ≤ k
  · have hp : k+1=2*((k+1)/2) := by omega
    by_cases hd : 3 ∣ k+1
    · exact divisor3 safe (by omega) hd
    rcases Interior.tilted_cases safe (by omega) hp (by omega)
      (Nat.prime_three.coprime_iff_not_dvd.mpr hd) with h1|h2
    · exact light_case safe (by omega) hp h1
    · exact heavy_case safe hk' hp h2
  have h : k=545 ∨ k=549 := by omega
  rcases h with rfl|rfl
  · exact divisor3 safe (by decide) (by decide)
  · exact divisor5 safe (by decide) (by decide)

end Erdos176.Residual

#print axioms Erdos176.Residual.by_short_divisor
#print axioms Erdos176.Residual.three
#print axioms Erdos176.Residual.one
