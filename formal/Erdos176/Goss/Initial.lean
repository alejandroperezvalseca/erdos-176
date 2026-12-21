import Erdos176.Goss.Certification

/-! Goss's square bound through 31, starting from the lengths alone. -/
namespace Erdos176.Goss

set_option maxHeartbeats 0

theorem through31 (k : ℕ) (hk : 2 ≤ k) (hle : k ≤ 31) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  refine Pivots.Packed.certify_sound (by omega) (by omega) ?_
  have h : (List.range 15).all (fun t => Pivots.Packed.certify (3+2*t)) := by
    native_decide
  have hn := List.all_eq_true.mp h ((k-3)/2) (List.mem_range.mpr (by omega))
  rwa [show 3+2*((k-3)/2)=k by omega] at hn

theorem upper15 : ForcesTwo (15^2) 15 := through31 15 (by decide) (by decide)
theorem upper21 : ForcesTwo (21^2) 21 := through31 21 (by decide) (by decide)
theorem upper25 : ForcesTwo (25^2) 25 := through31 25 (by decide) (by decide)
theorem upper27 : ForcesTwo (27^2) 27 := through31 27 (by decide) (by decide)

end Erdos176.Goss

#print axioms Erdos176.Goss.through31
