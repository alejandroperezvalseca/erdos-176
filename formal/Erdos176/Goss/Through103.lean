import Erdos176.Goss.Through95

/-! Optional native proof for the odd lengths from 97 to 103. -/
namespace Erdos176.Goss

set_option maxHeartbeats 0

theorem through103 (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 103) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hi : k ≤ 95
  · exact through95 k hk hi
  exact packed_batch 97 4 k (by omega) (by omega) (by native_decide)
    ((k-97)/2) (by omega) (by omega)

end Erdos176.Goss
#print axioms Erdos176.Goss.through103
