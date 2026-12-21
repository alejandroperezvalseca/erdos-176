import Erdos176.Goss.BatchProof

/-! Independent finite calculation at length 125. -/
namespace Erdos176.Goss
set_option maxHeartbeats 0

theorem upper125 : ForcesTwo (125^2) 125 :=
  Pivots.Packed.Batch.certify_sound (by decide) (by decide) (by native_decide)

end Erdos176.Goss
#print axioms Erdos176.Goss.upper125
