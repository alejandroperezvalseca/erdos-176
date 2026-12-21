import Erdos176.Goss.Cases.K121
import Erdos176.Goss.Cases.K123
import Erdos176.Goss.Cases.K125
import Erdos176.Goss.Through119
import Erdos176.Goss.OneTwentySeven

/-! Optional native proof for the odd lengths from 121 to 125. Use the standalone proof for 127. -/
namespace Erdos176.Goss

set_option maxHeartbeats 0

theorem through127 (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 127) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hi : k ≤ 119
  · exact through119 k hk hi
  by_cases hl : k=127
  · subst k
    exact upper127
  have h : k=121 ∨ k=123 ∨ k=125 := by omega
  rcases h with rfl|rfl|rfl
  · exact upper121
  · exact upper123
  · exact upper125

end Erdos176.Goss
#print axioms Erdos176.Goss.through127
