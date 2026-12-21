import Erdos176.Charges.Bound
import Erdos176.Sectors.OneFiftyOne

/-! The period-152 comparison removes the last matrix above 147. -/
namespace Erdos176

theorem goss_outside_five (k : ℕ) (hk : 128 ≤ k)
    (hs : k ∉ [133,135,141,145,147]) : ForcesTwo (k^2) k := by
  by_cases hu : k=151
  · subst k
    exact Sectors.square151
  apply goss_outside_six k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs ⊢
  tauto

theorem goss_from_148 (k : ℕ) (hk : 148 ≤ k) : ForcesTwo (k^2) k := by
  apply goss_outside_five k (by omega)
  simp
  omega

end Erdos176

#print axioms Erdos176.goss_from_148
#print axioms Erdos176.goss_outside_five
