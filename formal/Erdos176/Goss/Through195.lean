import Erdos176.Goss.Through183
import Erdos176.Goss.InputProof
import Erdos176.Goss.Cases.K187
import Erdos176.Goss.Cases.K193
import Erdos176.Goss.Cases.K195
import Erdos176.Cycle.Bound

/-! Collect the separately evaluated lengths. -/
namespace Erdos176.Goss

theorem through195 (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 195) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hi : k ≤ 183
  · exact through183 k hk hi
  by_cases hd : 149 ≤ k ∧ 3 ∣ k+1
  · exact goss_short_divisor k (Or.inl hd)
  by_cases hf : 176 ≤ k ∧ 5 ∣ k+1
  · exact goss_short_divisor k (Or.inr (Or.inl hf))
  apply Input.sound (by omega) (by omega)
  have h : k=187 ∨ k=193 ∨ k=195 := by
    by_cases h : k≤189 <;> omega
  rcases h with rfl|rfl|rfl
  · exact Input.checked187
  · exact Input.checked193
  · exact Input.checked195

end Erdos176.Goss

#print axioms Erdos176.Goss.through195
