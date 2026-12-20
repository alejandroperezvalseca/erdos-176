import Erdos176.Cert.Exact

/-! The upper bound for length 29. The general prime construction gives
the matching lower bound by a separate argument. -/
namespace Erdos176
open Cert

def certificate29 : String := include_str "../../resultados/cota29paridad.txt"

set_option maxHeartbeats 0 in
theorem check814 : margin (readCert 814 29 certificate29) = 3372224660355 := by
  native_decide

theorem upper29 : ForcesTwo 814 29 :=
  from_file 814 29 (by decide) certificate29 (by rw [check814]; decide)

end Erdos176
#print axioms Erdos176.upper29
