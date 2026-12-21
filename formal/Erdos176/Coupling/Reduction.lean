import Erdos176.Cycle.Bound

/-! A reduction with only nine exceptions above 157. -/
namespace Erdos176

def lastNine : List ℕ := [163,165,171,175,177,183,187,193,201]

private lemma cover : ∀ i ∈ Finset.range 44,
    let k := 158+i
    k%2=0 ∨ 3 ∣ k+1 ∨ (164 ≤ k ∧ 5 ∣ k+1) ∨ (195 ≤ k ∧ 7 ∣ k+1) ∨
    k=159 ∨ k=181 ∨ k ∈ lastNine := by decide +kernel

theorem goss_outside_nine (k : ℕ) (hk : 158 ≤ k) (hm : k ∉ lastNine) :
    ForcesTwo (k^2) k := by
  by_cases hu : 202 ≤ k
  · exact goss_large k (by omega)
  have he := cover (k-158) (Finset.mem_range.mpr (by omega))
  dsimp only at he
  rw [Nat.add_sub_of_le hk] at he
  rcases he with h|h|h|h|rfl|rfl|h
  · exact Goss.even_case k (by omega) h
  · exact goss_short_divisor k (Or.inl ⟨by omega,h⟩)
  · exact Stability.from_impossible (fun _ safe => Restore.divisor5 safe h.1 h.2)
  · exact Stability.from_impossible (fun _ safe => Restore.divisor7 safe h.1 h.2)
  · exact Stability.from_impossible (fun _ => Coupling.at159)
  · exact Stability.from_impossible (fun _ => Coupling.at181)
  exact (hm h).elim

end Erdos176

#print axioms Erdos176.goss_outside_nine
