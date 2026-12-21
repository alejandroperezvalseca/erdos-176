import Erdos176.Goss.Input

/-! Rebuild the remaining reflection blocks between 80 and 120. -/
namespace Erdos176.Goss.Input

set_option maxHeartbeats 0
set_option Elab.async false

def selected : List Nat := [81,83,85,87,89,91,93,97,99,103,105,109,111,115,117]

theorem selected_checked : selected.all check := by native_decide

end Erdos176.Goss.Input
