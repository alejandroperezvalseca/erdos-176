import Erdos176.Sieve.Factors

/-! Distinct sets of primes give orthogonal functions over a common period. -/
namespace Erdos176.Sieve
open Finset
variable {a b d e i j k m n p q r s t u x y z N X Y Z : ℕ}
set_option maxHeartbeats 850000

def term (S : Finset ℕ) (n : ℕ) := ∏ p ∈ S, localWeight p n
def includeAt (S : Finset ℕ) (p n : ℕ) := if p ∈ S then localWeight p n else 1
def joint (S T : Finset ℕ) (p n : ℕ) := includeAt S p n * includeAt T p n

variable {S T : Finset ℕ}

lemma term_size (hs : primes S) (n : ℕ) : |term S n|≤1 := by
  rw [term,abs_prod]
  apply le_trans (prod_le_prod (fun p _ => abs_nonneg _) (fun p hp => local_size (hs p hp) n))
  simp

lemma term_period (S : Finset ℕ) : periodic (modulus S) (term S) :=
  prod_periodic S localWeight fun _ _ => local_periodic _

lemma term_extended (hs : S ⊆ T) (n : ℕ) :
    (∏ p ∈ T, includeAt S p n) = term S n := by
  simp only [includeAt,← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,term]

lemma joint_period (S T : Finset ℕ) (p : ℕ) : periodic p (joint S T p) := by
  intro a b hab
  simp only [joint,includeAt,local_periodic p a b hab]

lemma joint_terms (S T : Finset ℕ) (n : ℕ) :
    (∏ p ∈ S ∪ T, joint S T p n) = term S n * term T n := by
  simp only [joint,prod_mul_distrib]
  rw [term_extended subset_union_left,term_extended subset_union_right]

lemma primes_union (hs : primes S) (ht : primes T) : primes (S ∪ T) :=
  fun p hp => (mem_union.mp hp).elim (hs p) (ht p)

lemma off_zero (hs : primes S) (ht : primes T) (hne : S≠T) :
    (∑ n ∈ range (modulus (S ∪ T)), term S n * term T n) = 0 := by
  have he := independent (S ∪ T) (joint S T) (primes_union hs ht) (fun _ _ => joint_period _ _ _)
  simp_rw [joint_terms] at he
  rw [he]
  have hx : ∃ p, (p∈S ∧ p∉T) ∨ (p∈T ∧ p∉S) := by
    by_contra! h
    apply hne
    exact Subset.antisymm (fun p hp => (h p).1 hp) (fun p hp => (h p).2 hp)
  obtain ⟨p,hp⟩ := hx
  rcases hp with ⟨hp,hq⟩|⟨hp,hq⟩
  · apply prod_eq_zero (mem_union.mpr (Or.inl hp) : p∈S ∪ T)
    simp only [joint,includeAt,if_pos hp,if_neg hq,mul_one,local_zero (hs p hp)]
  apply prod_eq_zero (mem_union.mpr (Or.inr hp) : p∈S ∪ T)
  simp only [joint,includeAt,if_pos hp,if_neg hq,one_mul,local_zero (ht p hp)]

lemma diag_small (hs : primes S) :
    (∑ n ∈ range (modulus S), term S n * term S n) ≤ (2:ℚ)^S.card := by
  have he := independent S (fun p n => localWeight p n*localWeight p n) hs
    (by intro p _ a b hab;simp only [local_periodic p a b hab])
  simp only [prod_mul_distrib] at he
  unfold term
  rw [he]
  refine le_trans (prod_le_prod ?_ (fun p hp => local_square (hs p hp))) ?_
  · intro p _
    exact sum_nonneg fun i _ => mul_self_nonneg _
  rw [prod_const]

end Erdos176.Sieve
