import Erdos176.Stability.Contradiction
import Erdos176.Four.Bound
import Mathlib.Data.Nat.Sqrt

/-! A square-root error term and the odd-divisor criterion in the original finite interval. -/
namespace Erdos176.Stability
open Finset Four
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

lemma from_impossible (h : ∀ g, Safe n k g → False) : ForcesTwo n k := by
  intro F hf
  let g (i : ℕ) := if F (i+1)^2=1 then F (i+1) else 1
  have hg : Period.Signs g := by
    intro i
    unfold g
    split
    · exact Cert.sign_of_sq (by assumption)
    · exact Or.inl rfl
  by_contra hb
  apply h g
  refine ⟨hg,?_⟩
  intro a d hd he
  have eq : ap k g a d = ap k F (a+1) d := by
    apply sum_congr rfl
    intro i hi
    have hh := Nat.mul_le_mul_right d (show i ≤ k-1 by rw [mem_range] at hi; omega)
    rw [show a+1+i*d=a+i*d+1 by omega]
    exact if_pos (hf _ (by omega) (by omega))
  rw [eq]
  have hu : ¬2 ≤ |ap k F (a+1) d| :=
    fun hu => hb ⟨a+1,d,by omega,hd,by omega,hu⟩
  omega

/-- An arithmetic condition sufficient for Goss's conjecture. -/
theorem odd_divisor (k : ℕ) (hk : 2 ≤ k) (r : ℕ) (hr : 1<r)
    (hor : r%2=1) (hd : r ∣ k+1) (hbig : 100*r^2 ≤ k) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact Four.enlarge (Goss.even_case k hk he) (by omega)
  exact from_impossible (fun _ safe =>
    divisor_impossible safe hk (by omega) r hr hor hd hbig)

/-- The square-root estimate for large odd lengths, independent of finite certificates. -/
theorem square_large (k : ℕ) (hk : 101 ≤ k) (ho : k%2=1) :
    ForcesTwo (k^2+Nat.sqrt (25*k)) k := by
  by_cases h : k/2 ≤ Nat.sqrt (25*k)
  · exact Four.enlarge (Four.finite_large k (by omega) ho) (by omega)
  have he := Nat.lt_succ_sqrt (25*k)
  rw [← sq,Nat.succ_eq_add_one] at he
  exact from_impossible (fun _ safe =>
    extra_impossible hk ho _ (by omega) he.le safe)

/-- A bound for all lengths with error at most ⌊5√k⌋. -/
theorem square_all (k : ℕ) (hk : 2 ≤ k) :
    ForcesTwo (k^2+Nat.sqrt (25*k)) k := by
  by_cases he : k%2=0
  · exact Four.enlarge (Goss.even_case k hk he) (by omega)
  by_cases hl : k ≤ 100
  · have hs : k/2 ≤ Nat.sqrt (25*k) := by
      by_contra hb
      have h := Nat.lt_succ_sqrt (25*k)
      have hh := Nat.mul_self_le_mul_self (show (Nat.sqrt (25*k)).succ ≤ k/2 by omega)
      have hu := Nat.mul_self_le_mul_self (show 2*(k/2) ≤ k by omega)
      nlinarith
    exact Four.enlarge (Four.all_lengths k hk) (by omega)
  exact square_large k (by omega) (by omega)

end Erdos176.Stability
#print axioms Erdos176.Stability.odd_divisor
#print axioms Erdos176.Stability.square_large
#print axioms Erdos176.Stability.square_all
