import Erdos176.Sieve.Loss

/-! The harmonic weight of odd pairs with squarefree product. -/
namespace Erdos176.Sieve
open Finset
variable {a b d e i j k m n p q r s t u x y z N X Y Z : ℕ}
set_option maxHeartbeats 850000

variable {B : ℕ}

def kept (a b : ℕ) := if Squarefree (a*b) then inv a*inv b else 0
def retained (B : ℕ) := ∑ a ∈ odds B, ∑ b ∈ odds B, kept a b

lemma odd_product (ha : a ∈ odds B) (hb : b ∈ odds B) :
    a*b≤B^2 ∧ a*b%2=1 := by
  obtain ⟨hl,hu⟩ := odd_mem ha
  obtain ⟨hm,hv⟩ := odd_mem hb
  rw [sq,Nat.mul_mod,hu,hv]
  exact ⟨Nat.mul_le_mul hl.le hm.le,by decide⟩

lemma one_pair (ha : a ∈ odds B) (hb : b ∈ odds B) :
    inv a*inv b ≤ kept a b + ∑ i ∈ range (B^2), loss (2*i+3) a b := by
  unfold kept
  split
  next => exact le_add_of_nonneg_right (sum_nonneg fun _ _ => loss_pos _ _ _)
  next h =>
    rw [zero_add]
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    obtain ⟨ht,hu⟩ := odd_product ha hb
    have hh := dvd_trans (dvd_mul_right p p) hd
    have hz := odd_dvd hu hh
    have h2 := hp.two_le
    have hl := Nat.le_of_dvd (by omega : 0<a*b) hh
    have hi : p/2-1 ∈ range (B^2) := mem_range.mpr (by omega)
    have he := single_le_sum (f:=fun i => loss (2*i+3) a b)
      (fun i _ => loss_pos _ _ _) hi
    simp only [show 2*(p/2-1)+3=p by omega] at he
    exact (loss_covers hp hd).trans he

lemma total_loss (B : ℕ) :
    (∑ a ∈ odds B, ∑ b ∈ odds B, ∑ i ∈ range (B^2), loss (2*i+3) a b) ≤
      3*(harmonic B)^2*(1/4) := by
  have he (a : ℕ) : (∑ b ∈ odds B, ∑ i ∈ range (B^2), loss (2*i+3) a b) =
      ∑ i ∈ range (B^2), ∑ b ∈ odds B, loss (2*i+3) a b := sum_comm
  simp_rw [he]
  rw [sum_comm]
  have hu := sum_le_sum (s:=range (B^2)) fun i _ => loss_bound B (2*i+3)
  rw [← mul_sum] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (series _) (by positivity))

lemma retained_floor (B : ℕ) : (harmonic B)^2 ≤ 4*retained B := by
  have he := sum_le_sum (s:=odds B) fun a ha => sum_le_sum (s:=odds B) fun b hb => one_pair ha hb
  simp only [sum_add_distrib] at he
  have ht := total_loss B
  unfold retained
  have hh : (∑ a ∈ odds B, ∑ b ∈ odds B, inv a*inv b) = (harmonic B)^2 := by
    rw [harmonic,sq,sum_mul_sum]
  linarith only [he,ht,hh]

end Erdos176.Sieve
