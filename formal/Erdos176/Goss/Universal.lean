import Erdos176.Coupling.Reduction
import Erdos176.Goss.Through157
import Erdos176.Goss.InputProof
import Erdos176.Goss.Cases.K163
import Erdos176.Goss.Cases.K165
import Erdos176.Goss.Cases.K171
import Erdos176.Goss.Cases.K175
import Erdos176.Goss.Cases.K177
import Erdos176.Goss.Cases.K183
import Erdos176.Goss.Cases.K187
import Erdos176.Goss.Cases.K193
import Erdos176.Goss.Cases.K201

/-! Goss's square bound for discrepancy two at every length.
The finite matrix instances use native evaluation. -/
namespace Erdos176

private theorem last_nine_checked (k : ℕ) (h : k ∈ lastNine) : Goss.Input.check k := by
  simp only [lastNine,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Goss.Input.checked163
  · exact Goss.Input.checked165
  · exact Goss.Input.checked171
  · exact Goss.Input.checked175
  · exact Goss.Input.checked177
  · exact Goss.Input.checked183
  · exact Goss.Input.checked187
  · exact Goss.Input.checked193
  · exact Goss.Input.checked201

/-- For every length at least two, the first k² signs force discrepancy at least two. -/
theorem goss (k : ℕ) (hk : 2 ≤ k) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact Goss.even_case k hk he
  by_cases hu : k ≤ 157
  · exact Goss.through157 k hk hu
  by_cases hm : k ∈ lastNine
  · exact Goss.Input.sound (by omega) (by omega) (last_nine_checked k hm)
  exact goss_outside_nine k (by omega) hm

/-- The same theorem with the interval, positive difference and sum written out. -/
theorem threshold_two_square (k : ℕ) (hk : 2 ≤ k) (f : ℕ → ℤ)
    (hf : ∀ i, 0 < i → i ≤ k^2 → f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ k^2 ∧
        2 ≤ |∑ i ∈ Finset.range k, f (a+i*d)| :=
  goss k hk f hf

end Erdos176

#print axioms Erdos176.goss
#print axioms Erdos176.threshold_two_square
