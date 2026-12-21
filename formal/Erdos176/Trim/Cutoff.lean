import Erdos176.Trim.Heavy
import Erdos176.Residual.Cutoff

/-! The two short gaps below the analytic thresholds use the divisor three. -/
namespace Erdos176.Trim
open Finset Four Stability Cycle Grid Cap Center Interior
variable {k h i j v : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
set_option maxHeartbeats 850000

theorem three (safe : Safe (k^2) k f) (hk : 428 ≤ k) (hm : k%4=3) : False := by
  by_cases hn : 435 ≤ k
  · exact even_half safe hn (h:=(k+1)/2) (by omega) (by omega)
  have he : k=431 := by omega
  exact Residual.divisor3 safe (by omega) (by omega)

theorem one (safe : Safe (k^2) k f) (hk : 482 ≤ k) (hm : k%4=1) : False := by
  by_cases hd : 3 ∣ k+1
  · exact Residual.divisor3 safe (by omega) hd
  have hn : 487 ≤ k := by omega
  have hp : k+1=2*((k+1)/2) := by omega
  have hh : ((k+1)/2)%2=1 := by omega
  rcases le_total (2*imbalance (maincol k f)) ((k:ℤ)+1) with hl|hl
  · have hg : binary (maincol k f) := fun _ => safe.sign _
    have ht := light hp (model_binary k ((k+1)/2) f) (model_anti hp f) hh hg
      (large_total safe (by omega)) hl
    exact light_case safe hn hp ht
  exact heavy_case safe (by omega) hp hh (Nat.prime_three.coprime_iff_not_dvd.mpr hd) hl

end Erdos176.Trim

#print axioms Erdos176.Trim.three
#print axioms Erdos176.Trim.one
