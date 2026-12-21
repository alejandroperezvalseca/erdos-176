import Erdos176.Sieve.Products

/-! Complete periods and an elementary remainder estimate. -/
namespace Erdos176.Sieve
open Finset
variable {a b d e i j k m n p q r s t u x y z N X Y Z : ℕ}
set_option maxHeartbeats 850000

lemma multiples {F : ℕ → ℚ} (hf : periodic q F) (t : ℕ) :
    (∑ i ∈ range (t*q), F i) = (t:ℚ)*∑ i ∈ range q, F i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he (i : ℕ) (_ : i ∈ range q) : F (t*q+i) = F i := by
      apply hf
      rw [Nat.add_comm]
      exact Nat.add_mul_mod_self_right _ _ _
    rw [Nat.succ_mul,sum_range_add,ih,sum_congr rfl he,Nat.cast_succ,add_mul,one_mul]

lemma incomplete {F : ℕ → ℚ} (hq : 0<q) (hf : periodic q F) (hb : ∀ n, F n≤1)
    {c : ℚ} (hc : 0≤c) (ht : (∑ i ∈ range q, F i) ≤ (q:ℚ)*c) (N : ℕ) :
    (∑ i ∈ range N, F i) ≤ (N:ℚ)*c+q := by
  have he : N/q*q+N%q=N := by rw [Nat.mul_comm,Nat.div_add_mod]
  conv => lhs;arg 1;rw [← he]
  rw [sum_range_add,multiples hf]
  have hr := sum_le_sum (s:=range (N%q)) (fun i _ => hb (N/q*q+i))
  rw [sum_const,card_range,nsmul_eq_mul,mul_one] at hr
  have hh : ((N/q:ℕ):ℚ)*q ≤ (N:ℚ) := by exact_mod_cast Nat.div_mul_le_self N q
  have hu : ((N%q:ℕ):ℚ) ≤ q := by exact_mod_cast (Nat.mod_lt N hq).le
  linarith only [hr,hu,mul_le_mul_of_nonneg_right hh hc,
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℚ) (N/q))]

variable {S T : Finset ℕ}

lemma joint_size (hs : primes S) (ht : primes T) (n : ℕ) : term S n * term T n ≤ 1 := by
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul (term_size hs n) (term_size ht n)
    (abs_nonneg _) zero_le_one

lemma common_period (S T : Finset ℕ) :
    periodic (modulus (S ∪ T)) (fun n => term S n*term T n) := by
  have ht := prod_periodic (S ∪ T) (joint S T) (fun _ _ => joint_period S T _)
  simpa only [joint_terms] using ht

lemma period_size (hs : primes S) :
    modulus (S ∪ T) ≤ modulus S * modulus T := by
  have he : 0<modulus (S ∩ T) :=
    mod_pos fun p hp => hs p (mem_inter.mp hp).1
  unfold modulus
  rw [← prod_union_inter]
  exact Nat.le_mul_of_pos_right _ he

lemma off_sum (hs : primes S) (ht : primes T) (hne : S≠T) (N : ℕ) :
    (∑ n ∈ range N, term S n * term T n) ≤ (modulus S:ℚ)*modulus T := by
  have hh := incomplete (mod_pos (primes_union hs ht)) (common_period S T)
    (joint_size hs ht) (c:=0) le_rfl (by rw [off_zero hs ht hne,mul_zero]) N
  rw [mul_zero,zero_add] at hh
  exact hh.trans (by exact_mod_cast period_size (T:=T) hs)

lemma diag_sum (hs : primes S) (N : ℕ) :
    (∑ n ∈ range N, term S n * term S n) ≤
      (N:ℚ)*(2^S.card/(modulus S:ℚ))+modulus S := by
  have hp := mod_pos hs
  have he : 0 < (modulus S:ℚ) := by exact_mod_cast hp
  refine incomplete hp (F:=fun n => term S n*term S n) ?_ (joint_size hs hs)
    (div_nonneg (by positivity) he.le) ?_ N
  · intro a b hab
    simp only [term_period S a b hab]
  rw [mul_div_cancel₀ _ he.ne']
  exact diag_small hs

end Erdos176.Sieve
