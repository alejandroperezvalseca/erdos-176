import Erdos176.Mirror.Rates

/-! The two exceptional lengths in either congruence class have small odd divisors of k+1. -/
namespace Erdos176.Mirror
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 850000
open Interior Grid Cap

def short_divisor (k : ℕ) : Prop :=
  (149 ≤ k ∧ 3 ∣ k+1) ∨ (215 ≤ k ∧ 5 ∣ k+1) ∨
  (281 ≤ k ∧ 7 ∣ k+1) ∨ (420 ≤ k ∧ 11 ∣ k+1)

theorem by_short_divisor (safe : Safe (k^2) k f) (hd : short_divisor k) : False := by
  rcases hd with h3|h5|h7|h11
  · exact divisor3 safe h3.1 h3.2
  · exact divisor5 safe h5.1 h5.2
  · exact divisor7 safe h7.1 h7.2
  · exact divisor11 safe h11.1 h11.2

theorem three (safe : Safe (k^2) k f) (hk : 376 ≤ k) (hm : k%4=3) : False := by
  by_cases hn : 386 ≤ k
  · exact even_half safe hn (h:=(k+1)/2) (by omega) (by omega)
  have he : k=379 ∨ k=383 := by omega
  rcases he with rfl|rfl
  · exact divisor5 safe (by decide) (by decide)
  · exact divisor3 safe (by decide) (by decide)

theorem one (safe : Safe (k^2) k f) (hk : 422 ≤ k) (hm : k%4=1) : False := by
  by_cases hd : 3 ∣ k+1
  · exact divisor3 safe (by omega) hd
  by_cases hn : 430 ≤ k
  case neg =>
    have he : k=425 ∨ k=429 := by omega
    rcases he with rfl|rfl
    · exact divisor3 safe (by decide) (by decide)
    · exact divisor5 safe (by decide) (by decide)
  have hp : k+1=2*((k+1)/2) := by omega
  have hh : ((k+1)/2)%2=1 := by omega
  rcases le_total (2*imbalance (maincol k f)) ((k:ℤ)+1) with hl|hl
  · have hg : binary (maincol k f) := fun _ => safe.sign _
    have ht := light hp (model_binary k ((k+1)/2) f) (model_anti hp f) hh hg
      (large_total safe (by omega)) hl
    exact light_case safe hn hp ht
  exact heavy_case safe (by omega) hp hh (Nat.prime_three.coprime_iff_not_dvd.mpr hd) hl

end Erdos176.Mirror

#print axioms Erdos176.Mirror.three
#print axioms Erdos176.Mirror.one

#print axioms Erdos176.Mirror.by_short_divisor
