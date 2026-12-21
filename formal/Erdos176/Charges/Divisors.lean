import Erdos176.Charges.Settings
import Erdos176.Stability.Bound

/-! The ten comparisons with an odd divisor of the period. -/
namespace Erdos176.Charges
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

lemma apply_divisor (safe : Safe (k^2) k f) (hk : 64 ≤ k) (hp : k+1=2*h)
    (hr : 2 ≤ r) (ho : r%2=1) (hd : r ∣ k+1)
    (ok : Pass setting k (divisor k r) (byDivisor k r)) : False :=
  impossible safe (by omega) hp _ _ ok (divisor_covers safe (by omega) hp hr ho hd (by omega))

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

theorem div107 : ForcesTwo (107^2) 107 :=
  Stability.from_impossible fun _ h =>
    apply_divisor h (by decide) (h:=54) (by decide) (r:=3) (by decide) (by decide)
      (by decide) (by decide +kernel)

theorem div113 : ForcesTwo (113^2) 113 :=
  Stability.from_impossible fun _ h =>
    apply_divisor h (by decide) (h:=57) (by decide) (r:=3) (by decide) (by decide)
      (by decide) (by decide +kernel)

theorem div119 : ForcesTwo (119^2) 119 :=
  Stability.from_impossible fun _ h =>
    apply_divisor h (by decide) (h:=60) (by decide) (r:=3) (by decide) (by decide)
      (by decide) (by decide +kernel)

theorem div125 : ForcesTwo (125^2) 125 :=
  Stability.from_impossible fun _ h =>
    apply_divisor h (by decide) (h:=63) (by decide) (r:=3) (by decide) (by decide)
      (by decide) (by decide +kernel)

theorem div129 : ForcesTwo (129^2) 129 :=
  Stability.from_impossible fun _ h =>
    apply_divisor h (by decide) (h:=65) (by decide) (r:=5) (by decide) (by decide)
      (by decide) (by decide +kernel)

theorem div131 : ForcesTwo (131^2) 131 :=
  Stability.from_impossible fun _ h =>
    apply_divisor h (by decide) (h:=66) (by decide) (r:=3) (by decide) (by decide)
      (by decide) (by decide +kernel)

theorem div137 : ForcesTwo (137^2) 137 :=
  Stability.from_impossible fun _ h =>
    apply_divisor h (by decide) (h:=69) (by decide) (r:=3) (by decide) (by decide)
      (by decide) (by decide +kernel)

theorem div139 : ForcesTwo (139^2) 139 :=
  Stability.from_impossible fun _ h =>
    apply_divisor h (by decide) (h:=70) (by decide) (r:=5) (by decide) (by decide)
      (by decide) (by decide +kernel)

theorem div143 : ForcesTwo (143^2) 143 :=
  Stability.from_impossible fun _ h =>
    apply_divisor h (by decide) (h:=72) (by decide) (r:=3) (by decide) (by decide)
      (by decide) (by decide +kernel)

theorem div153 : ForcesTwo (153^2) 153 :=
  Stability.from_impossible fun _ h =>
    apply_divisor h (by decide) (h:=77) (by decide) (r:=7) (by decide) (by decide)
      (by decide) (by decide +kernel)

#print axioms div153

end Erdos176.Charges
