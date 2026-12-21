import Erdos176.Coupling.Reduction

/-! A reduction with seven exceptions above 157. -/
namespace Erdos176

def lastSeven : List ℕ := [163,165,171,175,177,183,187]

theorem goss_outside_seven (k : ℕ) (hk : 158 ≤ k) (hm : k ∉ lastSeven) :
    ForcesTwo (k^2) k := by
  by_cases hu : 188 ≤ k
  · exact goss_large k hu
  apply goss_outside_nine k hk
  simp only [lastNine,List.mem_cons,List.not_mem_nil,or_false]
  simp only [lastSeven,List.mem_cons,List.not_mem_nil,or_false] at hm
  omega

end Erdos176

#print axioms Erdos176.goss_outside_seven
