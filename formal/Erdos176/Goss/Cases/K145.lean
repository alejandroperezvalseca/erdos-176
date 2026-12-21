import Erdos176.Goss.Input

/-! Rebuild both reflection blocks at length 145. -/
namespace Erdos176.Goss.Input

set_option maxHeartbeats 0

theorem checked145 : check 145 := by native_decide

end Erdos176.Goss.Input
