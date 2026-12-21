import Erdos176.Goss.Through171
import Erdos176.Goss.InputProof
import Erdos176.Goss.Cases.K175
import Erdos176.Goss.Cases.K177
import Erdos176.Goss.Cases.K181
import Erdos176.Goss.Cases.K183
import Erdos176.Cycle.Bound

/-! Collect the separately evaluated lengths. -/
namespace Erdos176.Goss

theorem through183 (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 183) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hi : k ≤ 171
  · exact through171 k hk hi
  by_cases hd : 149 ≤ k ∧ 3 ∣ k+1
  · exact goss_short_divisor k (Or.inl hd)
  apply Input.sound (by omega) (by omega)
  have h : k=175 ∨ k=177 ∨ k=181 ∨ k=183 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact Input.checked175
  · exact Input.checked177
  · exact Input.checked181
  · exact Input.checked183

end Erdos176.Goss

#print axioms Erdos176.Goss.through183
