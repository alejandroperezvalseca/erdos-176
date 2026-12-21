import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Products of local functions on a squarefree period. -/
namespace Erdos176.Sieve
open Finset
variable {a b d e i j k m n p q r s t u x y z N X Y Z : ℕ}
set_option maxHeartbeats 850000

def modulus (S : Finset ℕ) := ∏ p ∈ S, p
def primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p
def periodic (q : ℕ) (F : ℕ → ℚ) := ∀ a b, Nat.ModEq q a b → F a = F b

lemma mod_pos {S : Finset ℕ} (h : primes S) : 0 < modulus S :=
  prod_pos fun p hp => (h p hp).pos

lemma by_crt (hp : 0<p) (hq : 0<q) (hc : Nat.Coprime p q)
    (F G : ℕ → ℚ) (hf : periodic p F) (hg : periodic q G) :
    (∑ i ∈ range (p*q), F i * G i) = (∑ i ∈ range p, F i)*(∑ j ∈ range q, G j) := by
  let f (i : ℕ) := (i%p,i%q)
  have he : Set.InjOn f (range (p*q)) := by
    intro a ha b hb huv
    have hu : Nat.ModEq p a b := congrArg Prod.fst huv
    have hv : Nat.ModEq q a b := congrArg Prod.snd huv
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hu,hv⟩).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  have hs : (range (p*q)).image f = (range p) ×ˢ (range q) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt i hp), mem_range.mpr (Nat.mod_lt i hq)⟩
    rw [card_image_of_injOn he,card_product,card_range,card_range,card_range]
  rw [sum_mul]
  simp only [mul_sum]
  rw [← sum_product (s:=range p) (t:=range q) (f:=fun a : ℕ × ℕ => F a.1*G a.2),
    ← hs,sum_image he]
  exact sum_congr rfl fun i _ => congrArg₂ (· * ·)
    (hf i (i%p) (by unfold Nat.ModEq;rw [Nat.mod_mod]))
    (hg i (i%q) (by unfold Nat.ModEq;rw [Nat.mod_mod]))

lemma prod_periodic (S : Finset ℕ) (F : ℕ → ℕ → ℚ) (hf : ∀ p ∈ S, periodic p (F p)) :
    periodic (modulus S) (fun n => ∏ p ∈ S, F p n) := by
  intro a b hab
  exact prod_congr rfl fun p hp =>
    hf p hp a b (hab.of_dvd (dvd_prod_of_mem (fun p => p) hp))

lemma independent (S : Finset ℕ) (F : ℕ → ℕ → ℚ) (hs : primes S)
    (hf : ∀ p ∈ S, periodic p (F p)) :
    (∑ n ∈ range (modulus S), ∏ p ∈ S, F p n) = ∏ p ∈ S, ∑ n ∈ range p, F p n := by
  induction S using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p S h ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht : primes S := fun q hq => hs q (mem_insert_of_mem hq)
    have hu : ∀ q ∈ S, periodic q (F q) := fun q hq => hf q (mem_insert_of_mem hq)
    have hc : Nat.Coprime p (modulus S) := by
      rw [hp.coprime_iff_not_dvd]
      intro hd
      have ha := Nat.mem_primeFactors.mpr ⟨hp,hd,(mod_pos ht).ne'⟩
      rw [modulus,Nat.primeFactors_prod ht] at ha
      exact h ha
    have he : modulus (insert p S)=p*modulus S := prod_insert h
    simp only [he,prod_insert h]
    rw [by_crt hp.pos (mod_pos ht) hc (F p) (fun i => ∏ q ∈ S, F q i)
      (hf p (mem_insert_self _ _)) (prod_periodic S F hu),ih ht hu]

end Erdos176.Sieve
