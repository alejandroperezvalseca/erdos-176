import Erdos176.Goss.Input

/-! Rebuild both reflection blocks at length 129. -/
namespace Erdos176.Goss.Input

set_option maxHeartbeats 0

theorem checked129 : check 129 := by native_decide

end Erdos176.Goss.Input
