import Erdos176.Goss.Certification
import Erdos176.Four.Bound

/-!
A standalone instance of the arithmetic checker. It needs no table of
coefficients or pivots and does not import any smaller computed cases.
Build with 'lake build Erdos176.Goss.OneTwentySeven'.
-/
namespace Erdos176

set_option maxHeartbeats 0

theorem upper127 : ForcesTwo (127^2) 127 :=
  Goss.Pivots.Packed.certify_sound (by decide) (by decide) (by native_decide)

theorem exact127 (n : ℕ) : ForcesTwo n 127 ↔ 16129 ≤ n := by
  constructor
  · intro hn
    exact le_of_not_gt (fun h => mersenne_lower 6 127 n (by decide) (by decide) h hn)
  · exact Four.enlarge upper127

end Erdos176
#print axioms Erdos176.exact127
