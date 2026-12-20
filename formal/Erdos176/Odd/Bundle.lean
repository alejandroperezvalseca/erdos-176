import Erdos176.Odd.Round

/-! A divisor of k + 1 gives a variance bound throughout the inner strips. -/
namespace Erdos176.Odd
open Finset Stability Center
open Four (Safe)
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {s r b j : ℕ}

lemma shorten_estimate (hf : Period.Signs f) (hj : 2*j<k) (b : ℕ) :
    |column k j f b-ap (k-1) f b (k+1)| ≤ 2*(j:ℤ) := by
  induction j with
  | zero =>
    have hx : column k 0 f b=ap (k-1) f b (k+1) := by
      simp only [column,height,mul_zero,tsub_zero,ap]
      apply sum_congr rfl
      intro r _
      have he : cell k 0 b r=((b+r*(k+1):ℕ):ℤ) := by unfold cell;push_cast;ring
      rw [atIdx,he,Int.toNat_natCast]
    simp [hx]
  | succ j ih =>
    have hh := abs_le.mp (ih (by omega))
    rw [shorten hj f b] at hh
    rcases at_sign hf (cell k j b 0) with h|h <;>
      rcases at_sign hf (cell k j b (height k (j+1)+1)) with g|g <;>
      rw [h,g] at hh <;> rw [abs_le] <;> omega

lemma group_bound (safe : Safe (k^2) k f) (hr : 2 ≤ r) (hs : 0<s)
    (hp : r*s=k+1) (hk : 2 ≤ k) (hj : 2*j<k) (hb : b<s) :
    |∑ i ∈ range r, column k j f (b+i*s)| ≤ 2*(r:ℤ)*(j+1:ℤ) := by
  have hh := sum_le_sum (s:=range r) (fun i _ => shorten_estimate safe.sign hj (b+i*s))
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  have he := (abs_sum_le_sum_abs _ _).trans hh
  rw [sum_sub_distrib] at he
  have hu := abs_le.mp (interlaced safe hk r s b hr hs hp hb)
  rw [abs_le] at he ⊢
  constructor <;> linarith

def stripPrice (k r j : ℕ) : ℤ :=
  ((k:ℤ)-1-2*j)^2-(2*(r:ℤ)*(j+1:ℤ))^2

lemma strip_odd (safe : Safe (k^2) k f) (hr : 2 ≤ r) (ho : r%2=1)
    (hd : r ∣ k+1) (hk : 2 ≤ k) (hj : 2*j<k) :
    ((k:ℤ)+1)*stripPrice k r j ≤ r*variance k j f := by
  obtain ⟨s,hp⟩ := hd
  have hs : 0<s := by
    by_contra hb
    rw [show s=0 by omega,mul_zero] at hp
    omega
  have he : variance k j f=∑ b ∈ range s, ∑ i ∈ range r, spread k j f (b+i*s) := by
    unfold variance
    conv => lhs; arg 1; arg 1; rw [hp]
    rw [blocks,sum_comm]
    simp only [add_comm _ (_*s)]
  have hh (b : ℕ) (hb : b ∈ range s) :
      stripPrice k r j ≤ ∑ i ∈ range r, spread k j f (b+i*s) := by
    unfold stripPrice spread
    rw [← height_int hj]
    exact odd_variance (Nat.cast_nonneg _) ho _ (fun i => column_bound safe.sign k j _)
      (group_bound safe hr hs hp.symm hk hj (mem_range.mp hb))
  have hl := sum_le_sum hh
  rw [sum_const,card_range,nsmul_eq_mul,← he] at hl
  have hp' : (k:ℤ)+1=r*s := by exact_mod_cast hp
  rw [hp',mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by omega)

end Erdos176.Odd
