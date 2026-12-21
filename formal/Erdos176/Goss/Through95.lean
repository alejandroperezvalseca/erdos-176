import Erdos176.Goss.Through79

/-! Optional native proof for the odd lengths from 81 to 95. -/
namespace Erdos176.Goss

set_option maxHeartbeats 0

theorem through95 (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 95) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hi : k ≤ 79
  · exact through79 k hk hi
  exact packed_batch 81 8 k (by omega) (by omega) (by native_decide)
    ((k-81)/2) (by omega) (by omega)

end Erdos176.Goss
#print axioms Erdos176.Goss.through95
