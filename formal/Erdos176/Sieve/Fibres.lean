import Erdos176.Sieve.Surplus
import Erdos176.Sieve.Upper

/-! Count ordered representations d=ab by the possible prime factors of a. -/
namespace Erdos176.Sieve
open Finset
variable {a b d e i j k m n p q r s t u x y z N X Y Z : ℕ}
set_option maxHeartbeats 850000

def pairs (B : ℕ) := (odds B ×ˢ odds B).filter (fun x => Squarefree (x.1*x.2))
def value (x : ℕ × ℕ) := x.1*x.2
def fibre (B d : ℕ) := (pairs B).filter (fun x => value x=d)
variable {B : ℕ}

lemma pairs_mass (B : ℕ) : retained B = ∑ x ∈ pairs B, inv (value x) := by
  rw [pairs,sum_filter,sum_product]
  simp only [retained,kept,value,inv_mul]

lemma represented {x : ℕ × ℕ} (hx : x∈pairs B) : value x ∈ moduli (B^2) := by
  obtain ⟨hu,hh⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  obtain ⟨hl,ho⟩ := odd_product ha hb
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),ho,hh⟩

lemma fibre_dvd {x : ℕ × ℕ} (hx : x∈fibre B d) : x.1∣d :=
  ⟨x.2,(mem_filter.mp hx).2.symm⟩

lemma fibre_card (B : ℕ) (hd : Squarefree d) : (fibre B d).card ≤ 2^d.primeFactors.card := by
  let f (x : ℕ × ℕ) := x.1.primeFactors
  have he (x : ℕ × ℕ) (hx : x∈fibre B d) : modulus (f x)=x.1 :=
    Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd (fibre_dvd hx))
  have hi : Set.InjOn f (fibre B d) := by
    intro x hx y hy hh
    have hu := (he x hx).symm.trans ((congrArg modulus hh).trans (he y hy))
    have ha : x.1*x.2=d := (mem_filter.mp hx).2
    have hb : y.1*y.2=d := (mem_filter.mp hy).2
    have hp : 0<y.1 := Nat.pos_of_ne_zero (fun h => hd.ne_zero (by rw [← hb,h,zero_mul]))
    rw [hu] at ha
    exact Prod.ext hu (Nat.eq_of_mul_eq_mul_left hp (ha.trans hb.symm))
  have hs : (fibre B d).image f ⊆ d.primeFactors.powerset := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_powerset.mpr (Nat.primeFactors_mono (fibre_dvd hx) hd.ne_zero)
  rw [← card_powerset,← card_image_of_injOn hi]
  exact card_le_card hs

lemma mass_lower (B : ℕ) : retained B ≤ mass (B^2) := by
  rw [pairs_mass,← sum_fiberwise_of_maps_to (g:=value)
    (t:=moduli (B^2)) (fun x hx => represented hx)]
  refine sum_le_sum fun d hd => ?_
  have hs := (in_moduli hd).2.2
  have hu : ((fibre B d).card:ℚ) ≤ (2:ℚ)^d.primeFactors.card := by
    exact_mod_cast fibre_card B hs
  have he (x : ℕ × ℕ) (hx : x∈fibre B d) : inv (value x) = inv d :=
    congrArg inv (mem_filter.mp hx).2
  change (∑ x ∈ fibre B d, inv (value x)) ≤ _
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,coeff,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hu (inv_nonneg d) |>.trans
    (by simp [inv])

lemma ample (t : ℕ) : ((t:ℚ)+1)^2 ≤ 64*mass ((2^(t+1))^2) := by
  have hh := mul_self_le_mul_self (show (0:ℚ)≤((t:ℚ)+1)/4 by
    exact div_nonneg (by positivity) (by decide)) (harmonic_lower t)
  linarith only [hh,retained_floor (2^(t+1)),mass_lower (2^(t+1))]

end Erdos176.Sieve
