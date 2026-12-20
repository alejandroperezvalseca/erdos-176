import Erdos176.Cert.Exact
import Mathlib.Data.Nat.Prime.Defs

/-! A purely symbolic lower bound for k one less than a power of two.
No certificate and no native computation enter the counterexample. -/
namespace Erdos176
open Finset

namespace Mersenne

/-- Starting at zero, alternate blocks of h positive and h negative signs. -/
def stripe (h x : ℕ) : ℤ := if x/h%2 = 0 then 1 else -1

lemma stripe_flip (h x d : ℕ) (hh : 0 < h) (ho : d%2 = 1) :
    stripe h (x+h*d) = -stripe h x := by
  unfold stripe
  rw [Nat.add_mul_div_left x d hh]
  split_ifs <;> omega

lemma split_sum (h : ℕ) (f : ℕ → ℤ) (a d : ℕ) :
    ap (2*h) f a d = ap h f a d + ap h f (a+h*d) d := by
  unfold ap
  rw [two_mul, sum_range_add]
  simp only [add_mul,add_assoc]

lemma odd_step (h a d : ℕ) (hh : 0 < h) (ho : d%2 = 1) :
    ap (2*h) (stripe h) a d = 0 := by
  have he : ap h (stripe h) (a+h*d) d = -ap h (stripe h) a d := by
    unfold ap
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [show a+h*d+i*d=a+i*d+h*d by omega]
    exact stripe_flip h _ d hh ho
  rw [split_sum,he,add_neg_cancel]

lemma halve_step (h a b l : ℕ) :
    ap l (stripe (2*h)) a (2*b) = ap l (stripe h) (a/2) b := by
  apply sum_congr rfl
  intro i _
  unfold stripe
  rw [← Nat.div_div_eq_div_mul,show i*(2*b)=2*(i*b) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- A complete block of 2^(m+1) terms cancels for every smaller positive step. -/
theorem full (m a d : ℕ) (hd : 0 < d) (hu : d < 2*2^m) :
    ap (2*2^m) (stripe (2^m)) a d = 0 := by
  induction m generalizing a d with
  | zero =>
    simp only [pow_zero,mul_one] at hu
    exact odd_step _ _ _ (by decide) (by omega)
  | succ m ih =>
    rw [pow_succ'] at hu ⊢
    by_cases ho : d%2=1
    · exact odd_step _ _ _ (by positivity) ho
    have hh (x : ℕ) : ap (2*2^m) (stripe (2*2^m)) x d = 0 := by
      have he : d = 2*(d/2) := by omega
      rw [he,halve_step]
      exact ih _ _ (by omega) (by omega)
    rw [split_sum,hh,hh,zero_add]

/-- Restricting the infinite word to [1,n] still lets us use one auxiliary term. -/
lemma missing_term (m k a d : ℕ) (hk : k+1=2*2^m) (ha : 0 < a)
    (hd : 0 < d) (hu : d < k+1) :
    |ap k (fun x => stripe (2^m) (x-1)) a d| = 1 := by
  have he : ap k (fun x => stripe (2^m) (x-1)) a d = ap k (stripe (2^m)) (a-1) d := by
    apply sum_congr rfl
    intro i _
    dsimp
    rw [show a+i*d-1=a-1+i*d by omega]
  have z : ap (k+1) (stripe (2^m)) (a-1) d = 0 := by
    rw [hk]
    exact full m _ _ hd (by omega)
  unfold ap at z
  rw [sum_range_succ] at z
  rw [he]
  unfold ap
  rw [eq_neg_of_add_eq_zero_left z]
  unfold stripe
  split <;> decide

end Mersenne

/-- All lengths k ≥ 2 with k+1 a power of two satisfy N(k,2) ≥ k². -/
theorem mersenne_lower (m k n : ℕ) (hk : 2 ≤ k) (hm : k+1 = 2*2^m)
    (hn : n < k^2) : ¬ ForcesTwo n k := by
  intro hf
  let f (x : ℕ) := Mersenne.stripe (2^m) (x-1)
  have hs : ∀ i, 0 < i → i ≤ n → f i ^ 2 = 1 := by
    intro i _ _
    unfold f Mersenne.stripe
    split <;> decide
  obtain ⟨a,d,ha,hd,he,h⟩ := hf f hs
  have hu : d < k+1 := by
    by_contra hb
    have h1 := Nat.mul_le_mul_left (k-1) (le_of_not_gt hb)
    have h2 : (k-1)*(k+1)+1 = k^2 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
    omega
  have h1 : |ap k f a d| = 1 := Mersenne.missing_term _ _ _ _ hm ha hd hu
  omega

theorem lower31 (n : ℕ) (hn : n < 961) : ¬ ForcesTwo n 31 :=
  mersenne_lower 4 31 n (by decide) (by decide) hn

/-- Even the upper-bound half of the proposed equality fails at the prime 31. -/
theorem prime_formula_false :
    ¬ (∀ p : ℕ, Nat.Prime p → 11 ≤ p → ForcesTwo (p*(p-1)+2) p) := by
  intro hc
  exact lower31 932 (by decide) (hc 31 (by decide) (by decide))

end Erdos176
#print axioms Erdos176.mersenne_lower
#print axioms Erdos176.prime_formula_false
