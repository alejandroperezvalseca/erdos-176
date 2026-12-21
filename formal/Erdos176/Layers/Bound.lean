import Erdos176.Bias.Reduction
import Erdos176.Layers.Cutoff

/-! Goss's square bound from 158, checked by kernel reduction. -/
namespace Erdos176
open Layers

theorem goss_from_158 (k : ℕ) (hk : 158 ≤ k) : ForcesTwo (k^2) k := by
  by_cases hm : k ∈ lastSeven
  · apply Stability.from_impossible
    intro f safe
    simp only [lastSeven,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Layers.four safe (by decide) (by decide) ready163 (by rw [even163];decide)
    · exact Layers.two safe (by decide) (by decide) (by decide) ready165
        (by rw [heavy165];decide) (by rw [bias165];decide)
    · exact Layers.four safe (by decide) (by decide) ready171 (by rw [even171];decide)
    · exact Layers.four safe (by decide) (by decide) ready175 (by rw [even175];decide)
    · exact Layers.two safe (by decide) (by decide) (by decide) ready177
        (by rw [heavy177];decide) (by rw [bias177];decide)
    · exact Layers.four safe (by decide) (by decide) ready183 (by rw [even183];decide)
    · exact Layers.four safe (by decide) (by decide) ready187 (by rw [even187];decide)
  exact goss_outside_seven k hk hm

end Erdos176

#print axioms Erdos176.goss_from_158
