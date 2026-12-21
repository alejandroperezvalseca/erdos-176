import Erdos176.Charges.Settings
import Erdos176.Charges.Branches

/-! The two comparisons at half-period 79 and the finite cubic inequality. -/
namespace Erdos176.Charges
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

theorem cubic157 : Valid 157 11 := by decide +kernel

theorem gap157 :
    bound setting 157 (light 157) (secondWeights 157) - limit setting 157 =
      5528133149892880966917381265263528 := by decide +kernel

theorem light157 : Pass setting 157 (light 157) (secondWeights 157) := by
  decide +kernel

theorem tilted157 : Pass setting 157 (tiltedBill 157) (firstWeights 157) := by
  decide +kernel

#print axioms light157
#print axioms tilted157

end Erdos176.Charges
