import Erdos176.Goss.Input

/-! Rebuild both reflection blocks at length 201. -/
namespace Erdos176.Goss.Input

set_option maxHeartbeats 0

theorem checked201 : check 201 := by native_decide

end Erdos176.Goss.Input
