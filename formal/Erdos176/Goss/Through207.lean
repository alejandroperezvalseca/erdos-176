import Erdos176.Goss.Through195
import Erdos176.Goss.InputProof
import Erdos176.Goss.Cases.K201
import Erdos176.Goss.Cases.K205
import Erdos176.Goss.Cases.K207
import Erdos176.Cycle.Bound

/-! Collect the separately evaluated lengths. -/
namespace Erdos176.Goss

theorem through207 (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 207) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hi : k ≤ 195
  · exact through195 k hk hi
  by_cases hd : 149 ≤ k ∧ 3 ∣ k+1
  · exact goss_short_divisor k (Or.inl hd)
  by_cases hf : 176 ≤ k ∧ 5 ∣ k+1
  · exact goss_short_divisor k (Or.inr (Or.inl hf))
  apply Input.sound (by omega) (by omega)
  have h : k=201 ∨ k=205 ∨ k=207 := by
    have hn : k≠197 := by rintro rfl; exact hd (by decide)
    have hm : k≠199 := by rintro rfl; exact hf (by decide)
    have hr : k≠203 := by rintro rfl; exact hd (by decide)
    omega
  rcases h with rfl|rfl|rfl
  · exact Input.checked201
  · exact Input.checked205
  · exact Input.checked207

end Erdos176.Goss

#print axioms Erdos176.Goss.through207
