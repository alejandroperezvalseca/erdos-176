import Erdos176.Goss.BatchRange
import Erdos176.Goss.Through103

/-! Optional native proof for the odd lengths from 105 to 111. -/
namespace Erdos176.Goss

set_option maxHeartbeats 0

theorem through111 (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 111) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hi : k ≤ 103
  · exact through103 k hk hi
  exact batch_bounds 105 4 k (by omega) (by omega) (by native_decide)
    ((k-105)/2) (by omega) (by omega)

end Erdos176.Goss
#print axioms Erdos176.Goss.through111
