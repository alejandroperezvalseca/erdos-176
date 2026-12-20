import Erdos176.Goss.Replay
import Erdos176.Four.Bound

/-!
The first threshold beyond 31 obtained by combining the matrix replay with
the alternating block construction. Build this optional computation with
`lake build Erdos176.Goss.SixtyThree` from the formal directory.
-/
namespace Erdos176

set_option maxHeartbeats 0

theorem upper63 : ForcesTwo (63^2) 63 :=
  Goss.Pivots.replay_sound (by decide) (by decide) (by native_decide)

theorem exact63 (n : ℕ) : ForcesTwo n 63 ↔ 3969 ≤ n := by
  constructor
  · intro hn
    exact le_of_not_gt (fun h => mersenne_lower 5 63 n (by decide) (by decide) h hn)
  · exact Four.enlarge upper63

end Erdos176
#print axioms Erdos176.exact63
