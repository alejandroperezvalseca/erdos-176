import Erdos176.Layers.Bound
import Erdos176.Charges.Divisors
import Erdos176.Charges.Shorter
import Erdos176.Charges.OneFiftySeven

/-! Goss's square bound from 152 and improved cutoffs for three odd divisors. -/
namespace Erdos176

open Charges

theorem square157 : ForcesTwo (157^2) 157 := by
  apply Stability.from_impossible
  intro f safe
  rcases Charges.alternatives safe (by decide) (h:=79) (by decide) (by decide)
      (by decide) (by decide) cubic157 with h|h
  · exact Charges.impossible safe (by decide) (h:=79) (by decide) _ _ tilted157 h
  exact Charges.impossible safe (by decide) (h:=79) (by decide) _ _ light157 h

theorem goss_from_152 (k : ℕ) (hk : 152 ≤ k) : ForcesTwo (k^2) k := by
  by_cases hu : 158 ≤ k
  · exact goss_from_158 k hu
  by_cases he : k%2=0
  · exact Goss.even_case k (by omega) he
  have hh : k=153 ∨ k=155 ∨ k=157 := by omega
  rcases hh with rfl|rfl|rfl
  · exact div153
  · exact goss_short_divisor _ (Or.inl (by decide))
  exact square157

theorem goss_by_divisibility (k : ℕ)
    (hd : (95 ≤ k ∧ 3 ∣ k+1) ∨ (129 ≤ k ∧ 5 ∣ k+1) ∨ (153 ≤ k ∧ 7 ∣ k+1)) :
    ForcesTwo (k^2) k := by
  by_cases hu : 152 ≤ k
  · exact goss_from_152 k hu
  by_cases he : k%2=0
  · exact Goss.even_case k (by omega) he
  by_cases hs : 149 ≤ k ∧ 3 ∣ k+1
  · exact goss_short_divisor k (Or.inl hs)
  have ht : k=95 ∨ k=101 ∨ k=107 ∨ k=113 ∨ k=119 ∨ k=125 ∨ k=129 ∨ k=131 ∨ k=137 ∨ k=139 ∨ k=143 := by
    rcases hd with hd|hd|hd
    · omega
    · omega
    omega
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact div95
  · exact div101
  · exact div107
  · exact div113
  · exact div119
  · exact div125
  · exact div129
  · exact div131
  · exact div137
  · exact div139
  · exact div143

theorem goss_outside_six (k : ℕ) (hk : 128 ≤ k)
    (hs : k ∉ [133,135,141,145,147,151]) : ForcesTwo (k^2) k := by
  by_cases hu : 152 ≤ k
  · exact goss_from_152 k hu
  by_cases he : k%2=0
  · exact Goss.even_case k (by omega) he
  have rest : ∀ i ∈ List.range 152, 128 ≤ i → i%2=1 →
      i ∉ [133,135,141,145,147,151] →
      (95 ≤ i ∧ 3 ∣ i+1) ∨ (129 ≤ i ∧ 5 ∣ i+1) := by decide +kernel
  rcases rest k (List.mem_range.mpr (by omega)) hk (by omega) hs with h|h
  · exact goss_by_divisibility k (Or.inl h)
  exact goss_by_divisibility k (Or.inr (Or.inl h))

end Erdos176

#print axioms Erdos176.goss_from_152
#print axioms Erdos176.goss_by_divisibility
#print axioms Erdos176.goss_outside_six
