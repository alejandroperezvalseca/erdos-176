import Erdos176.Goss.Through157
import Erdos176.Goss.InputProof
import Erdos176.Goss.Cases.K159
import Erdos176.Goss.Cases.K163
import Erdos176.Goss.Cases.K165
import Erdos176.Goss.Cases.K169
import Erdos176.Goss.Cases.K171
import Erdos176.Cycle.Bound

/-! Collect the separately evaluated lengths. -/
namespace Erdos176.Goss

theorem through171 (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 171) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hi : k ≤ 157
  · exact through157 k hk hi
  by_cases hd : 149 ≤ k ∧ 3 ∣ k+1
  · exact goss_short_divisor k (Or.inl hd)
  apply Input.sound (by omega) (by omega)
  have h : k=159 ∨ k=163 ∨ k=165 ∨ k=169 ∨ k=171 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact Input.checked159
  · exact Input.checked163
  · exact Input.checked165
  · exact Input.checked169
  · exact Input.checked171

end Erdos176.Goss

#print axioms Erdos176.Goss.through171
