import Erdos176.Goss.Replay
import Erdos176.Goss.Initial

/-!
Extending the earlier range by a batch of four matrix checks. The native
computation builds and checks both factors, starting from the lengths alone.
-/
namespace Erdos176.Goss
open Pivots

set_option maxHeartbeats 0

theorem batch (a count k : ℕ) (hk : 3 ≤ k) (ho : k%2=1)
    (ht : (List.range count).all (fun t => replay (a+2*t)))
    (i : ℕ) (hi : i < count) (he : a+2*i = k) : ForcesTwo (k^2) k := by
  refine replay_sound hk ho ?_
  rw [← he]
  exact List.all_eq_true.mp ht i (List.mem_range.mpr hi)

theorem through39 (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 39) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hi : k ≤ 31
  · exact through31 k hk hi
  exact batch 33 4 k (by omega) (by omega) (by native_decide)
    ((k-33)/2) (by omega) (by omega)

end Erdos176.Goss
#print axioms Erdos176.Goss.through39
