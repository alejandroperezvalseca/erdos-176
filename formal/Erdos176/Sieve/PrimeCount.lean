import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A prime-count lower bound from the central binomial coefficient. -/
namespace Erdos176.Sieve
open Finset
variable {a b d e i j k m n p q r s t u x y z N X Y Z : ℕ}
set_option maxHeartbeats 850000

def pool (N : ℕ) := (range (N+1)).filter Nat.Prime

lemma central_lower (hn : 4≤n) : 2^n ≤ n.centralBinom := by
  have he := Nat.four_pow_lt_mul_centralBinom n hn
  rw [show (4:ℕ)=2^2 by decide,← pow_mul,two_mul,pow_add] at he
  have hh := Nat.mul_le_mul_right n.centralBinom (Nat.lt_two_pow_self (n:=n)).le
  exact le_of_mul_le_mul_left ((he.le).trans hh) (by positivity)

lemma central_upper (hn : 4≤n) (hN : 2*n≤N) : n.centralBinom ≤ N^(pool N).card := by
  let F (p : ℕ) := p^n.centralBinom.factorization p
  have he : (∏ p ∈ pool (2*n), F p) = n.centralBinom := by
    refine Eq.trans ?_ (Nat.prod_pow_factorization_centralBinom n)
    exact prod_subset (filter_subset _ _) fun p hp h => by
      have hh : ¬Nat.Prime p := fun ht => h (mem_filter.mpr ⟨hp,ht⟩)
      simp only [F,Nat.factorization_eq_zero_of_not_prime _ hh,pow_zero]
  have hs : pool (2*n) ⊆ pool N := by
    intro p hp
    obtain ⟨h0,h1⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨range_mono (Nat.succ_le_succ hN) h0,h1⟩
  have hu (p : ℕ) (_ : p∈pool (2*n)) : F p≤N := by
    unfold F
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact (Nat.pow_factorization_choose_le (by omega : 0<2*n)).trans hN
  have hh := prod_le_prod (fun p _ => Nat.zero_le _) hu
  rw [he,prod_const] at hh
  exact hh.trans (Nat.pow_le_pow_right (by omega) (card_le_card hs))

theorem prime_supply (hN : 8≤N) (ht : N≤2^(800*t)) :
    N ≤ 3200*t*(pool N).card := by
  let n := N/2
  have hn : 4≤n := by unfold n;omega
  have he := (central_lower hn).trans
    ((central_upper hn (by unfold n;omega : 2*n≤N)).trans
      (Nat.pow_le_pow_left ht (pool N).card))
  rw [← pow_mul] at he
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp he
  have hu : N≤4*n := by unfold n;omega
  linarith only [hu,hh]

end Erdos176.Sieve
