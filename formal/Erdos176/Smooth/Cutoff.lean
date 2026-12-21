import Erdos176.Smooth.Bands
import Erdos176.Smooth.Divisors
import Erdos176.Mirror.Cutoff

/-! Assemble the finite and infinite comparisons for odd lengths. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Interior Grid Cap

theorem three (safe : Safe (k^2) k f) (hk : 268 ≤ k) (hm : k%4=3) : False := by
  by_cases hn : 376 ≤ k
  · exact Mirror.three safe hn hm
  exact even_half safe hk (by omega) (h:=(k+1)/2) (by omega) (by omega)

theorem one (safe : Safe (k^2) k f) (hk : 278 ≤ k) (hm : k%4=1) : False := by
  by_cases hd : 3 ∣ k+1
  · exact Mirror.divisor3 safe (by omega) hd
  by_cases hn : 422 ≤ k
  · exact Mirror.one safe hn hm
  by_cases hb : 292 ≤ k
  case neg =>
    have he : k=285 ∨ k=289 := by omega
    rcases he with rfl|rfl
    · exact divisor11 safe (by decide) (by decide)
    · exact divisor5 safe (by decide) (by decide)
  have hp : k+1=2*((k+1)/2) := by omega
  have hh : ((k+1)/2)%2=1 := by omega
  rcases le_total (2*imbalance (maincol k f)) ((k:ℤ)+1) with hl|hl
  · have hg : binary (maincol k f) := fun _ => safe.sign _
    have ht := light hp (model_binary k ((k+1)/2) f) (model_anti hp f) hh hg
      (large_total safe (by omega)) hl
    exact light_case safe hb (by omega) hp hh ht
  exact heavy_case safe hb (by omega) hp hh (Nat.prime_three.coprime_iff_not_dvd.mpr hd) hl

#print axioms three
#print axioms one

end Erdos176.Smooth
