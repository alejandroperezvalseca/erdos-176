import Erdos176.Coupling.Test
import Erdos176.Truncation.Cutoff

/-! Thirteen scalar comparisons. The kernel checks all of them directly. -/
namespace Erdos176.Coupling
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

lemma check159_5 : valid 159 10 32 2550 5 (Smooth.price 159 5) := by
  decide +kernel

lemma check181_7 : valid 181 10 33 2900 7 (Smooth.price 181 7) := by
  decide +kernel

lemma check205_main : valid 205 11 33 3000 20 (Diagonal.price 205) := by
  decide +kernel

lemma check205_shifted : valid 205 11 33 2950 20 (Interlace.secondPrice 205) := by
  decide +kernel

lemma check205_light : valid 205 9 36 2900 (27*((205:ℤ)+1)) (Truncation.joint 205) := by
  decide +kernel

lemma check207_even : valid 207 10 35 2900 (720*((207:ℤ)+1)) (Quartets.lower 207) := by
  decide +kernel

lemma check211_even : valid 211 10 35 2950 (720*((211:ℤ)+1)) (Quartets.lower 211) := by
  decide +kernel

lemma check213_main : valid 213 11 34 3050 20 (Diagonal.price 213) := by
  decide +kernel

lemma check213_shifted : valid 213 11 34 3050 20 (Interlace.secondPrice 213) := by
  decide +kernel

lemma check213_light : valid 213 10 35 3000 (27*((213:ℤ)+1)) (Truncation.joint 213) := by
  decide +kernel

lemma check217_main : valid 217 11 34 3100 20 (Diagonal.price 217) := by
  decide +kernel

lemma check217_shifted : valid 217 11 34 3050 20 (Interlace.secondPrice 217) := by
  decide +kernel

lemma check217_light : valid 217 10 35 3000 (27*((217:ℤ)+1)) (Truncation.joint 217) := by
  decide +kernel

end Erdos176.Coupling
