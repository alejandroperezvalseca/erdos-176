import Erdos176.Goss.Through111

/-! Optional native proof for the odd lengths from 113 to 119. -/
namespace Erdos176.Goss

set_option maxHeartbeats 0

theorem through119 (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 119) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hi : k ≤ 111
  · exact through111 k hk hi
  exact batch_bounds 113 4 k (by omega) (by omega) (by native_decide)
    ((k-113)/2) (by omega) (by omega)

end Erdos176.Goss
#print axioms Erdos176.Goss.through119
