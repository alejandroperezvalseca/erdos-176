import Erdos176.Sieve.Remainder

/-! Sum over squarefree odd moduli up to Z. A survivor has all terms positive. -/
namespace Erdos176.Sieve
open Finset
variable {a b d e i j k m n p q r s t u x y z N X Y Z : ℕ}
set_option maxHeartbeats 850000

def moduli (Z : ℕ) := (range (Z+1)).filter (fun d => d%2=1 ∧ Squarefree d)
def coeff (d : ℕ) := (2:ℚ)^d.primeFactors.card / d
def mass (Z : ℕ) := ∑ d ∈ moduli Z, coeff d
def sample (Z n : ℕ) := ∑ d ∈ moduli Z, term d.primeFactors n

def survives (Z n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3≤p → p≤Z → ¬p ∣ n ∧ ¬p ∣ n+1

lemma factors_prime (d : ℕ) : primes d.primeFactors :=
  fun _ hp => Nat.prime_of_mem_primeFactors hp

lemma in_moduli (hd : d ∈ moduli Z) : d≤Z ∧ d%2=1 ∧ Squarefree d := by
  simpa only [moduli,mem_filter,mem_range,Nat.lt_succ_iff] using hd

lemma recover (hd : d ∈ moduli Z) : modulus d.primeFactors=d :=
  Nat.prod_primeFactors_of_squarefree (in_moduli hd).2.2

lemma coeff_pos (d : ℕ) : 0≤coeff d :=
  div_nonneg (by positivity) (Nat.cast_nonneg _)

lemma survivor (hs : survives Z n) : sample Z n = mass Z := by
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hl,ho,hq⟩ := in_moduli hd
  have he (p : ℕ) (hp : p∈d.primeFactors) : localWeight p n = 2/(p:ℚ) := by
    have hh := Nat.prime_of_mem_primeFactors hp
    have hu := Nat.dvd_of_mem_primeFactors hp
    have h2 : p≠2 := by
      intro hx
      rw [hx,Nat.dvd_iff_mod_eq_zero] at hu
      omega
    have := hh.two_le
    obtain ⟨h0,h1⟩ := hs p hh (by omega) ((Nat.le_of_dvd (by omega) hu).trans hl)
    simp [localWeight,hit,h0,h1]
  rw [term,prod_congr rfl he,prod_div_distrib,prod_const,← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hq,coeff]

lemma single_bound (hd : d∈moduli Z) (he : e∈moduli Z) (N : ℕ) :
    (∑ n ∈ range N, term d.primeFactors n*term e.primeFactors n) ≤
      (if d=e then (N:ℚ)*coeff d else 0)+(Z:ℚ)^2 := by
  have hu : (d:ℚ)≤Z := by exact_mod_cast (in_moduli hd).1
  by_cases hh : d=e
  · subst e
    have ha := diag_sum (factors_prime d) N
    rw [recover hd] at ha
    rw [if_pos rfl,coeff]
    have hv : (Z:ℚ) ≤ (Z:ℚ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2≠0) Z
    exact ha.trans (add_le_add le_rfl (hu.trans hv))
  have hn : d.primeFactors ≠ e.primeFactors := by
    intro ht
    exact hh (by rw [← recover hd,ht,recover he])
  have ha := off_sum (factors_prime d) (factors_prime e) hn N
  rw [recover hd,recover he] at ha
  rw [if_neg hh,zero_add,sq]
  exact ha.trans (mul_le_mul hu (by exact_mod_cast (in_moduli he).1)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _))

lemma sample_square (N Z : ℕ) :
    (∑ n ∈ range N, (sample Z n)^2) ≤ (N:ℚ)*mass Z + ((Z:ℚ)+1)^4 := by
  have hu := sum_le_sum (s:=moduli Z) fun d hd => sum_le_sum (s:=moduli Z)
    fun e he => single_bound hd he N
  have hh (d : ℕ) (hd : d∈moduli Z) :
      (∑ e ∈ moduli Z, if d=e then (N:ℚ)*coeff d else 0) = (N:ℚ)*coeff d := by simp [hd]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  rw [sum_congr rfl hh,← mul_sum] at hu
  have hc : ((moduli Z).card:ℚ) ≤ (Z:ℚ)+1 := by
    exact_mod_cast (show (moduli Z).card ≤ Z+1 from (card_filter_le _ _).trans (card_range _).le)
  have he := mul_self_le_mul_self (Nat.cast_nonneg (α:=ℚ) (moduli Z).card) hc
  have hs : (∑ n ∈ range N, (sample Z n)^2) =
      ∑ d ∈ moduli Z, ∑ e ∈ moduli Z, ∑ n ∈ range N,
        term d.primeFactors n*term e.primeFactors n := by
    simp only [sample,sq,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [hs,mass]
  have hx : 0≤(Z:ℚ) := Nat.cast_nonneg _
  linarith only [hu,mul_le_mul_of_nonneg_right he (sq_nonneg (Z:ℚ)),hx,sq_nonneg (Z:ℚ),
    show (0:ℚ)≤Z^3 by positivity]

end Erdos176.Sieve
