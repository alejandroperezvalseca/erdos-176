import Erdos176.Sieve.Independence

/-! Subtract the two forbidden classes from their local density. -/
namespace Erdos176.Sieve
open Finset
variable {a b d e i j k m n p q r s t u x y z N X Y Z : ℕ}
set_option maxHeartbeats 850000

def hit (p n : ℕ) : ℚ := if p ∣ n ∨ p ∣ n+1 then 1 else 0
def localWeight (p n : ℕ) : ℚ := 2/(p:ℚ)-hit p n

lemma hit_bit (p n : ℕ) : hit p n = 0 ∨ hit p n = 1 := by
  unfold hit
  split <;> simp

lemma local_periodic (p : ℕ) : periodic p (localWeight p) := by
  intro a b hab
  simp only [localWeight,hit,hab.dvd_iff (dvd_refl _),(hab.add_right 1).dvd_iff (dvd_refl _)]

lemma local_size (hp : Nat.Prime p) (n : ℕ) : |localWeight p n|≤1 := by
  have hh : (2:ℚ)≤p := by exact_mod_cast hp.two_le
  have ha : (0:ℚ)<p := by exact_mod_cast hp.pos
  have he : (2:ℚ)/p≤1 := by rw [div_le_iff₀ ha,one_mul];exact hh
  unfold localWeight
  rw [abs_le]
  rcases hit_bit p n with h|h <;> rw [h] <;> constructor <;>
    linarith only [he,show (0:ℚ)≤2/p from div_nonneg (by decide) (Nat.cast_nonneg _)]

lemma hit_sum (hp : Nat.Prime p) : (∑ i ∈ range p, hit p i)=2 := by
  have ht := hp.two_le
  have h (i : ℕ) (hi : i ∈ range p) :
      hit p i = (if i=0 then (1:ℚ) else 0)+(if i=p-1 then 1 else 0) := by
    have hu := mem_range.mp hi
    have h1 : p ∣ i ↔ i=0 := by rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt hu]
    have h2 : p ∣ i+1 ↔ i=p-1 := by
      constructor
      · intro hd
        have := Nat.le_of_dvd (by omega : 0<i+1) hd
        omega
      intro hx
      rw [show i+1=p by omega]
    simp only [hit,h1,h2]
    split_ifs <;> first | omega | norm_num
  rw [sum_congr rfl h,sum_add_distrib]
  simp [hp.pos,show p-1<p by omega]
  norm_num

lemma local_zero (hp : Nat.Prime p) : (∑ i ∈ range p, localWeight p i)=0 := by
  have ha : (0:ℚ)<p := by exact_mod_cast hp.pos
  simp only [localWeight,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,hit_sum hp]
  field_simp
  ring

lemma local_square (hp : Nat.Prime p) :
    (∑ i ∈ range p, localWeight p i * localWeight p i) ≤ 2 := by
  let c := 2/(p:ℚ)
  have he (i : ℕ) (_ : i ∈ range p) :
      localWeight p i * localWeight p i ≤ c*c+(1-c)*hit p i := by
    change (c-hit p i)*(c-hit p i) ≤ _
    have hc : 0≤c := div_nonneg (by decide) (Nat.cast_nonneg _)
    rcases hit_bit p i with h|h <;> rw [h] <;> linarith only [hc]
  have hu := sum_le_sum he
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,hit_sum hp] at hu
  have hh : (p:ℚ)*c=2 := by
    have ha : (0:ℚ)<p := by exact_mod_cast hp.pos
    unfold c
    field_simp
  linarith only [hu,congrArg (fun x => x*c) hh]

end Erdos176.Sieve
