import Erdos176.Cert.Exact

/-! The upper bound for length 31 uses a single finite calculation. No parity
cuts beyond the arithmetic progressions and the coordinates are required. -/
namespace Erdos176
open Cert

def certificate31 : String := include_str "../../resultados/cota31.txt"

set_option maxHeartbeats 0 in
theorem check961 : 0 < margin (readCert 961 31 certificate31) := by
  native_decide

theorem upper31 : ForcesTwo 961 31 :=
  from_file 961 31 (by decide) certificate31 check961

end Erdos176
#print axioms Erdos176.upper31
