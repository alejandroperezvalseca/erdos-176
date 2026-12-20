import Erdos176.Cert.Exact

/-! Erdős 176 at k = 23. The two concrete checks use native_decide. -/
namespace Erdos176
open Cert

lemma check507 : ∀ a : Fin 508, ∀ d : Fin 24, 0 < a.val → 0 < d.val →
    a.val+22*d.val < 508 → |sumTrial 23 a.val d.val| < 2 := by
  native_decide

def certificate23 : String := include_str "../../resultados/cota23paridad.txt"

set_option maxHeartbeats 0 in
theorem check508 : margin (readCert 508 23 certificate23) = 3759457608673 := by
  native_decide

theorem upper23 : ForcesTwo 508 23 :=
  from_file 508 23 (by decide) certificate23 (by rw [check508]; decide)

theorem exact23 (n : ℕ) : ForcesTwo n 23 ↔ 508 ≤ n :=
  exact_of_check 23 508 (by decide) (by decide) check507 upper23 n

end Erdos176

#print axioms Erdos176.exact23
