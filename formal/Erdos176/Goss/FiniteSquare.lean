import Erdos176.Charges.Bound
import Erdos176.Goss.Through79
import Erdos176.Goss.Selected
import Erdos176.Goss.InputProof
import Erdos176.Goss.OneTwentySeven
import Erdos176.Goss.Cases.K121
import Erdos176.Goss.Cases.K123
import Erdos176.Goss.Cases.K133
import Erdos176.Goss.Cases.K135
import Erdos176.Goss.Cases.K141
import Erdos176.Goss.Cases.K145
import Erdos176.Goss.Cases.K147
import Erdos176.Goss.Cases.K151

/-! Matrix checks at 63 odd lengths, combined with the divisibility bounds. -/
namespace Erdos176.Goss

set_option maxHeartbeats 1500000

private theorem remaining :
    ∀ k ∈ List.range 152, 79 < k → k%2=1 →
    ¬ ((95 ≤ k ∧ 3 ∣ k+1) ∨ (129 ≤ k ∧ 5 ∣ k+1)) →
      k ∈ Input.selected ∨ k=121 ∨ k=123 ∨ k=127 ∨
      k=133 ∨ k=135 ∨ k=141 ∨ k=145 ∨ k=147 ∨ k=151 := by decide +kernel

theorem finite_square (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 151) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hi : k ≤ 79
  · exact through79 k hk hi
  by_cases hd : (95 ≤ k ∧ 3 ∣ k+1) ∨ (129 ≤ k ∧ 5 ∣ k+1)
  · exact goss_by_divisibility k (by tauto)
  have hc := remaining k (List.mem_range.mpr (by omega)) (by omega) (by omega) hd
  rcases hc with h|rfl|rfl|rfl|h
  · exact Input.sound (by omega) (by omega) (List.all_eq_true.mp Input.selected_checked k h)
  · exact upper121
  · exact upper123
  · exact upper127
  apply Input.sound (by omega) (by omega)
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Input.checked133
  · exact Input.checked135
  · exact Input.checked141
  · exact Input.checked145
  · exact Input.checked147
  · exact Input.checked151

end Erdos176.Goss

#print axioms Erdos176.Goss.finite_square
