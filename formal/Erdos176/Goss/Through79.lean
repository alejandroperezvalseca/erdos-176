import Erdos176.Goss.Range

/-! Optional native proof for the odd lengths from 65 to 79. -/
namespace Erdos176.Goss

set_option maxHeartbeats 0

theorem through79 (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 79) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hi : k ≤ 63
  · exact through63 k hk hi
  exact packed_batch 65 8 k (by omega) (by omega) (by native_decide)
    ((k-65)/2) (by omega) (by omega)

end Erdos176.Goss
#print axioms Erdos176.Goss.through79
