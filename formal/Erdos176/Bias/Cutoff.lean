import Erdos176.Bias.Weights
import Erdos176.Bias.Height
import Erdos176.Distinguished.Cutoff

/-! The last two odd lengths below 202 that can occur in the range from 188. -/
namespace Erdos176.Bias
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000
open Truncation
open Distinguished

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

lemma light193 : usable 193 9 2810 [266,241,215,189,161,128,78,0] 1 (price 193) := by
  decide +kernel

theorem at193 (safe : Safe (193^2) 193 f) : False := by
  have hp : 193+1=2*97 := by decide
  have hh : 97%2=1 := by decide
  obtain ⟨h0,h1⟩ := light_case safe (by decide) hp hh (by decide) heavy193
  refine use_weights safe (by decide) (by decide) light193 ?_
  intro j hj
  rw [one_mul]
  exact Bias.lower safe (by decide) hp hh hj h0 h1

theorem one (safe : Safe (k^2) k f) (hk : 188 ≤ k) (hm : k%4=1) : False := by
  by_cases hn : 194 ≤ k
  · exact Distinguished.one safe hn hm
  obtain rfl|rfl : k=189 ∨ k=193 := by omega
  · exact Restore.divisor5 safe (by decide) (by decide)
  · exact at193 safe

theorem three (safe : Safe (k^2) k f) (hk : 188 ≤ k) (hm : k%4=3) : False := by
  by_cases hn : 194 ≤ k
  · exact Distinguished.three safe hn hm
  have he : k=191 := by omega
  exact Mirror.divisor3 safe (by omega) (by omega)

#print axioms one
#print axioms three

end Erdos176.Bias
