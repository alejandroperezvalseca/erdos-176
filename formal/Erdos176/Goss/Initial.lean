import Erdos176.Goss.Small
import Erdos176.Initial

/-! Goss's conjecture up to and including 31, using the general formula
at composite odd lengths and the stronger, exact prime certificates. -/
namespace Erdos176.Goss

set_option maxHeartbeats 0

theorem upper15 : ForcesTwo (15^2) 15 := by_gap 15 (by decide) (by native_decide)
theorem upper21 : ForcesTwo (21^2) 21 := by_gap 21 (by decide) (by native_decide)
theorem upper25 : ForcesTwo (25^2) 25 := by_gap 25 (by decide) (by native_decide)
theorem upper27 : ForcesTwo (27^2) 27 := by_gap 27 (by decide) (by native_decide)

theorem through31 (k : ℕ) (hk : 2 ≤ k) (hle : k ≤ 31) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  have hh : k=3 ∨ k=5 ∨ k=7 ∨ k=9 ∨ k=11 ∨ k=13 ∨ k=15 ∨ k=17 ∨ k=19 ∨ k=21 ∨
      k=23 ∨ k=25 ∨ k=27 ∨ k=29 ∨ k=31 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact upper3
  · exact upper5
  · exact upper7
  · exact upper9
  · exact (exact11 _).mpr (by decide)
  · exact (exact13 _).mpr (by decide)
  · exact upper15
  · exact (exact17 _).mpr (by decide)
  · exact (exact19 _).mpr (by decide)
  · exact upper21
  · exact (exact23 _).mpr (by decide)
  · exact upper25
  · exact upper27
  · exact (exact29 _).mpr (by decide)
  · exact (exact31 _).mpr (by decide)

end Erdos176.Goss
#print axioms Erdos176.Goss.through31
