import Erdos176.Layers.Bound
import Erdos176.Goss.Through157

/-! Goss's square bound for discrepancy two at every length.
Only the finite matrix instances below 158 use native evaluation. -/
namespace Erdos176

/-- For every length at least two, the first k² signs force discrepancy at least two. -/
theorem goss (k : ℕ) (hk : 2 ≤ k) : ForcesTwo (k^2) k := by
  by_cases hu : k ≤ 157
  · exact Goss.through157 k hk hu
  exact goss_from_158 k (by omega)

/-- The same theorem with the interval, positive difference and sum written out. -/
theorem threshold_two_square (k : ℕ) (hk : 2 ≤ k) (f : ℕ → ℤ)
    (hf : ∀ i, 0 < i → i ≤ k^2 → f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ k^2 ∧
        2 ≤ |∑ i ∈ Finset.range k, f (a+i*d)| :=
  goss k hk f hf

end Erdos176

#print axioms Erdos176.goss
#print axioms Erdos176.threshold_two_square
