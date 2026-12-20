import Erdos176.Root
import Mathlib.Data.Nat.Sqrt

/-! Final statements. Only the values of f in the indicated initial interval matter. -/
namespace Erdos176
open Finset

def signExtend (f : ℕ → ℤ) (x : ℕ) : ℤ := if f x ^ 2 = 1 then f x else 1

lemma signExtend_sq (f : ℕ → ℤ) (x : ℕ) : signExtend f x ^ 2 = 1 := by
  unfold signExtend
  split <;> simp_all

lemma agree (N k a d : ℕ) (f : ℕ → ℤ)
    (hf : ∀ i, 0 < i → i ≤ N → f i ^ 2 = 1)
    (ha : 0 < a) (hend : a + (k-1)*d ≤ N) :
    ap k (signExtend f) a d = ap k f a d := by
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have h := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
  simp [signExtend,hf _ (show 0 < a+i*d by omega) (by omega)]

theorem threshold_two (k : ℕ) (hk : 3 ≤ k) (f : ℕ → ℤ)
    (hf : ∀ i, 0 < i → i ≤ 2*k^2-3 → f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ 2*k^2-3 ∧ 2 ≤ |ap k f a d| := by
  obtain ⟨a,d,ha,hd,he,h⟩ := two k hk _ (signExtend_sq f)
  rw [agree _ _ _ _ f hf ha he] at h
  exact ⟨a,d,ha,hd,he,h⟩

theorem threshold_root (k : ℕ) (hk : 6 ≤ k) (f : ℕ → ℤ)
    (hf : ∀ i, 0 < i → i ≤ 2*k*(k+8)*(Nat.sqrt k+1)-1 → f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ 2*k*(k+8)*(Nat.sqrt k+1)-1 ∧
        (k:ℤ) < ap k f a d ^ 2 := by
  obtain ⟨a,d,ha,hd,he,h⟩ := root_sharp k (Nat.sqrt k) hk
    (Nat.sqrt_lt'.mp (Nat.lt_succ_self _)) _ (signExtend_sq f)
  have he' : a+(k-1)*d ≤ 2*k*(k+8)*(Nat.sqrt k+1)-1 := by omega
  rw [agree _ _ _ _ f hf ha he'] at h
  exact ⟨a,d,ha,hd,he',h⟩

end Erdos176
#print axioms Erdos176.general
#print axioms Erdos176.threshold_two
#print axioms Erdos176.threshold_root
