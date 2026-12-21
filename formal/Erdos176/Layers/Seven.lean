import Erdos176.Layers.Coefficients

/-! The seven finite comparisons, including the two branches at each odd half-period. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

lemma even163 : margin 163 (evenFloor 163) =
    89358054064080630352473117137772 := by decide +kernel

theorem ready163 : Ready (kit 163) 163 (multipliers 163) := by
  decide +kernel

lemma heavy165 : margin 165 (heavyFloor 165) =
    123550445953976153588333228733554 := by decide +kernel

lemma bias165 : margin 165 (biasFloor 165) =
    163719340955284552011311779496133 := by decide +kernel

theorem ready165 : Ready (kit 165) 165 (multipliers 165) := by
  decide +kernel

lemma even171 : margin 171 (evenFloor 171) =
    598655938411231345054290300045924 := by decide +kernel

theorem ready171 : Ready (kit 171) 171 (multipliers 171) := by
  decide +kernel

lemma even175 : margin 175 (evenFloor 175) =
    969149335594673536129587469882980 := by decide +kernel

theorem ready175 : Ready (kit 175) 175 (multipliers 175) := by
  decide +kernel

lemma heavy177 : margin 177 (heavyFloor 177) =
    1822559546744777084046388858872763 := by decide +kernel

lemma bias177 : margin 177 (biasFloor 177) =
    2244216433449448911092974109569017 := by decide +kernel

theorem ready177 : Ready (kit 177) 177 (multipliers 177) := by
  decide +kernel

lemma even183 : margin 183 (evenFloor 183) =
    2021664865752634357812030313636236 := by decide +kernel

theorem ready183 : Ready (kit 183) 183 (multipliers 183) := by
  decide +kernel

lemma even187 : margin 187 (evenFloor 187) =
    2740117684015171575062469106994664 := by decide +kernel

theorem ready187 : Ready (kit 187) 187 (multipliers 187) := by
  decide +kernel

end Erdos176.Layers
