import Erdos176.Goss.Certification
import Erdos176.Goss.Extended

/-!
Extending the consecutive range by computing the two integer triangular
factors at each odd length from 41 to 63. This file is optional.
-/
namespace Erdos176.Goss
open Pivots

set_option maxHeartbeats 0

theorem packed_batch (a count k : ℕ) (hk : 3 ≤ k) (ho : k%2=1)
    (ht : (List.range count).all (fun t => Packed.certify (a+2*t)))
    (i : ℕ) (hi : i < count) (he : a+2*i = k) : ForcesTwo (k^2) k := by
  refine Packed.certify_sound hk ho ?_
  rw [← he]
  exact List.all_eq_true.mp ht i (List.mem_range.mpr hi)

theorem through63 (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 63) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hi : k ≤ 39
  · exact through39 k hk hi
  exact packed_batch 41 12 k (by omega) (by omega) (by native_decide)
    ((k-41)/2) (by omega) (by omega)

end Erdos176.Goss
#print axioms Erdos176.Goss.through63
