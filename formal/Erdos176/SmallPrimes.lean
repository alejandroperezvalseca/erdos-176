import Erdos176.Cert.Exact

/-! Independent certificates for previously tabulated primes between 11 and 17.
Together with the larger cases these let us check minimality. -/
namespace Erdos176
open Cert

lemma check111 : ∀ a : Fin 112, ∀ d : Fin 12, 0 < a.val → 0 < d.val →
    a.val+10*d.val < 112 → |sumTrial 11 a.val d.val| < 2 := by
  native_decide

def certificate11 : String := include_str "../../resultados/cota11paridad.txt"

set_option maxHeartbeats 0 in
theorem check112 : margin (readCert 112 11 certificate11) = 676367133506 := by
  native_decide

theorem upper11 : ForcesTwo 112 11 :=
  from_file 112 11 (by decide) certificate11 (by rw [check112]; decide)

theorem exact11 (n : ℕ) : ForcesTwo n 11 ↔ 112 ≤ n :=
  exact_of_check 11 112 (by decide) (by decide) check111 upper11 n

lemma check157 : ∀ a : Fin 158, ∀ d : Fin 14, 0 < a.val → 0 < d.val →
    a.val+12*d.val < 158 → |sumTrial 13 a.val d.val| < 2 := by
  native_decide

def certificate13 : String := include_str "../../resultados/cota13paridad.txt"

set_option maxHeartbeats 0 in
theorem check158 : margin (readCert 158 13 certificate13) = 982365696205 := by
  native_decide

theorem upper13 : ForcesTwo 158 13 :=
  from_file 158 13 (by decide) certificate13 (by rw [check158]; decide)

theorem exact13 (n : ℕ) : ForcesTwo n 13 ↔ 158 ≤ n :=
  exact_of_check 13 158 (by decide) (by decide) check157 upper13 n

lemma check273 : ∀ a : Fin 274, ∀ d : Fin 18, 0 < a.val → 0 < d.val →
    a.val+16*d.val < 274 → |sumTrial 17 a.val d.val| < 2 := by
  native_decide

def certificate17 : String := include_str "../../resultados/cota17paridad.txt"

set_option maxHeartbeats 0 in
theorem check274 : margin (readCert 274 17 certificate17) = 1845512999876 := by
  native_decide

theorem upper17 : ForcesTwo 274 17 :=
  from_file 274 17 (by decide) certificate17 (by rw [check274]; decide)

theorem exact17 (n : ℕ) : ForcesTwo n 17 ↔ 274 ≤ n :=
  exact_of_check 17 274 (by decide) (by decide) check273 upper17 n

end Erdos176
#print axioms Erdos176.exact11
#print axioms Erdos176.exact13
#print axioms Erdos176.exact17
