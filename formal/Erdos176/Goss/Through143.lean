import Erdos176.Goss.Through127
import Erdos176.Goss.InputProof
import Erdos176.Goss.Cases.K129
import Erdos176.Goss.Cases.K131
import Erdos176.Goss.Cases.K133
import Erdos176.Goss.Cases.K135
import Erdos176.Goss.Cases.K137
import Erdos176.Goss.Cases.K139
import Erdos176.Goss.Cases.K141
import Erdos176.Goss.Cases.K143

/-! Collect the separately evaluated lengths. -/
namespace Erdos176.Goss

theorem through143 (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 143) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hi : k ≤ 127
  · exact through127 k hk hi
  apply Input.sound (by omega) (by omega)
  have h : k=129 ∨ k=131 ∨ k=133 ∨ k=135 ∨ k=137 ∨ k=139 ∨ k=141 ∨ k=143 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Input.checked129
  · exact Input.checked131
  · exact Input.checked133
  · exact Input.checked135
  · exact Input.checked137
  · exact Input.checked139
  · exact Input.checked141
  · exact Input.checked143

end Erdos176.Goss

#print axioms Erdos176.Goss.through143
