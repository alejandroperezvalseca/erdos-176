import Erdos176.Goss.Through143
import Erdos176.Goss.InputProof
import Erdos176.Goss.Cases.K145
import Erdos176.Goss.Cases.K147
import Erdos176.Goss.Cases.K151
import Erdos176.Goss.Cases.K153
import Erdos176.Goss.Cases.K157
import Erdos176.Cycle.Bound

/-! Collect the separately evaluated lengths. -/
namespace Erdos176.Goss

theorem through157 (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 157) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hi : k ≤ 143
  · exact through143 k hk hi
  by_cases hd : 149 ≤ k ∧ 3 ∣ k+1
  · exact goss_short_divisor k (Or.inl hd)
  apply Input.sound (by omega) (by omega)
  have h : k=145 ∨ k=147 ∨ k=151 ∨ k=153 ∨ k=157 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact Input.checked145
  · exact Input.checked147
  · exact Input.checked151
  · exact Input.checked153
  · exact Input.checked157

end Erdos176.Goss

#print axioms Erdos176.Goss.through157
