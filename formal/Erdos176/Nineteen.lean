import Erdos176.Cert.Exact

/-! Erdős 176 at k = 19, threshold 2. The finite computations use native_decide.
See Cert.sufficient for the soundness argument with no native computation. -/
namespace Erdos176
open Cert

lemma check343 : ∀ a : Fin 344, ∀ d : Fin 20, 0 < a.val → 0 < d.val →
    a.val+18*d.val < 344 → |sumTrial 19 a.val d.val| < 2 := by
  native_decide

def certificate19 : String := include_str "../../resultados/cota19paridad.txt"

set_option maxHeartbeats 0 in
theorem check344 : margin (readCert 344 19 certificate19) = 2526375150058 := by
  native_decide

theorem upper19 : ForcesTwo 344 19 :=
  from_file 344 19 (by decide) certificate19 (by rw [check344]; decide)

theorem exact19 (n : ℕ) : ForcesTwo n 19 ↔ 344 ≤ n :=
  exact_of_check 19 344 (by decide) (by decide) check343 upper19 n

end Erdos176

#print axioms Erdos176.Cert.sufficient
#print axioms Erdos176.exact19
