import Erdos176.Sieve.Weights

/-! Odd harmonic sums and the cost of divisibility by a fixed integer. -/
namespace Erdos176.Sieve
open Finset
variable {a b d e i j k m n p q r s t u x y z N X Y Z : ℕ}
set_option maxHeartbeats 850000

def odds (B : ℕ) := (range B).filter (fun i => i%2=1)
def inv (n : ℕ) := 1/(n:ℚ)
def harmonic (B : ℕ) := ∑ i ∈ odds B, inv i
def multiplesMass (B q : ℕ) := ∑ i ∈ (odds B).filter (fun i => q ∣ i), inv i
variable {B : ℕ}

lemma inv_nonneg (n : ℕ) : 0 ≤ inv n := div_nonneg zero_le_one (Nat.cast_nonneg _)
lemma harmonic_pos (B : ℕ) : 0≤harmonic B := sum_nonneg fun _ _ => inv_nonneg _
lemma inv_mul (a b : ℕ) : inv (a*b) = inv a * inv b := by
  simp only [inv,one_div,Nat.cast_mul,mul_inv]

lemma odd_mem (hi : i∈odds B) : i<B ∧ i%2=1 := by
  simpa only [odds,mem_filter,mem_range] using hi

lemma odd_dvd (hi : i%2=1) (hq : q ∣ i) : q%2=1 := by
  by_contra! h
  have he : 2 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have := Nat.dvd_iff_mod_eq_zero.mp (he.trans hq)
  omega

lemma multiples_bound (B q : ℕ) : multiplesMass B q ≤ inv q * harmonic B := by
  let V := (odds B).filter fun i => q ∣ i
  have hv (i : ℕ) (hi : i∈V) : q*(i/q)=i := Nat.mul_div_cancel' (mem_filter.mp hi).2
  have he : (∑ i ∈ V, inv i) = ∑ i ∈ V, inv q * inv (i/q) := by
    refine sum_congr rfl fun i hi => ?_
    rw [← inv_mul,hv i hi]
  have hi : Set.InjOn (fun i : ℕ => i/q) V := by
    intro i hi j hj he
    exact (hv i hi).symm.trans ((congrArg (fun t => q*t) he).trans (hv j hj))
  have hs : V.image (fun i => i/q) ⊆ odds B := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨hu,ho⟩ := odd_mem (mem_filter.mp hi).1
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self _ _) hu),
      odd_dvd ho ⟨q,Nat.div_mul_cancel (mem_filter.mp hi).2 |>.symm⟩⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f:=inv) hs fun _ _ _ => inv_nonneg _
  rw [sum_image hi] at hh
  change (∑ i ∈ V, inv i) ≤ _
  rw [he,← mul_sum]
  exact mul_le_mul_of_nonneg_left hh (inv_nonneg q)

lemma half_block (x : ℕ) (hx : 1≤x) :
    (1:ℚ)/4 ≤ ∑ i ∈ range x, inv (2*(x+i)+1) := by
  have hu (i : ℕ) (hi : i ∈ range x) :
      1/(4*(x:ℚ)) ≤ inv (2*(x+i)+1) := by
    rw [inv]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    exact_mod_cast (show 2*(x+i)+1 ≤ 4*x by rw [mem_range] at hi;omega)
  have he := sum_le_sum hu
  rw [sum_const,card_range,nsmul_eq_mul] at he
  refine le_trans (le_of_eq ?_) he
  have hh : (0:ℚ)<x := by exact_mod_cast hx
  field_simp

lemma dyadic (t : ℕ) :
    ((t:ℚ)+1)/4 ≤ ∑ i ∈ range (2^t), inv (2*i+1) := by
  induction t with
  | zero => norm_num [inv]
  | succ t ih =>
    rw [pow_succ,mul_two,sum_range_add,Nat.cast_succ]
    linarith only [ih,half_block (2^t) (Nat.one_le_pow _ _ (by decide))]

lemma harmonic_lower (t : ℕ) : ((t:ℚ)+1)/4 ≤ harmonic (2^(t+1)) := by
  let u (i : ℕ) := 2*i+1
  have hs : (range (2^t)).image u ⊆ odds (2^(t+1)) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    rw [mem_range] at hi
    simp only [odds,mem_filter,mem_range,u,pow_succ]
    omega
  have hi : Set.InjOn u (range (2^t)) := by
    intro a _ b _ he
    unfold u at he
    omega
  have he := sum_le_sum_of_subset_of_nonneg (f:=inv) hs fun _ _ _ => inv_nonneg _
  rw [sum_image hi] at he
  exact (dyadic t).trans he

end Erdos176.Sieve
