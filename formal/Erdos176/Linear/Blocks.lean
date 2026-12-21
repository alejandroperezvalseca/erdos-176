import Erdos176.Stability.Bound
import Erdos176.Cycle.Cyclic

/-! Bounds for a full row and a collection of interlaced columns on a shortened square. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def size (k : ℕ) := (k-1)*k

lemma size_add (hk : 1 ≤ k) : size k+k=k^2 := by
  rw [size,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk,sq]

lemma ap_abs (hf : Period.Signs f) (s a d : ℕ) : |ap s f a d| ≤ (s:ℤ) := by
  have he (t : ℕ) (_ : t ∈ range s) : |f (a+t*d)| ≤ 1 := by
    rcases hf (a+t*d) with h|h <;> rw [h] <;> decide
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
    le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum he)

lemma trim_two_right (safe : Safe n k f) (hk : 2 ≤ k) (hd : 0<d)
    (he : a+(k-1)*d < n) : |ap (k-2) f a d| ≤ 3 := by
  have hh := abs_le.mp (short_right safe (by omega) a d hd he)
  have hc := ap_succ (k-2) a d f
  rw [show k-2+1=k-1 by omega] at hc
  rw [abs_le]
  have := safe.sign (a+(k-2)*d)
  omega

lemma trim_two_left (safe : Safe n k f) (hk : 2 ≤ k) (hd : 0<d)
    (he : a+(k-1)*d < n) : |ap (k-2) f (a+2*d) d| ≤ 3 := by
  have hh := abs_le.mp (short_left safe (by omega) a d hd he)
  have hc := ap_succ (k-2) (a+d) d f
  rw [show k-2+1=k-1 by omega,← Period.step_move] at hc
  rw [two_mul,← add_assoc,abs_le]
  have := safe.sign (a+d)
  omega

lemma clipped (safe : Safe (size k) k f) (hk : 4 ≤ k)
    (hg : 0<g) (hb : b<g) (hr : 2 ≤ r) (hs : r*g ≤ k+1) :
    |ap (r*(k-2)) f b g| ≤ (r:ℤ)*3 := by
  have hn : r*(k-2)*g ≤ size k := by
    have hu := Nat.mul_le_mul_right (k-2) hs
    rw [show r*(k-2)*g=r*g*(k-2) by ring]
    have he := size_add (k:=k) (by omega)
    rw [Nat.add_mul,one_mul,Nat.mul_sub k k 2] at hu
    rw [sq] at he
    have := Nat.mul_le_mul_left k (by omega : 2 ≤ k)
    omega
  have hi (i : ℕ) (h : i ∈ range r) :
      |ap (k-2) f (b+i*(k-2)*g) g| ≤ 3 := by
    have hh := Nat.mul_le_mul_right g (Nat.mul_le_mul_right (k-2)
      (show i+1 ≤ r from mem_range.mp h))
    rw [Nat.succ_mul,add_mul] at hh
    have he : (k-1)*g=(k-2)*g+g := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one, show k-2+1=k-1 by omega]
    by_cases hz : i=0
    · have h2 := Nat.mul_le_mul_right g (Nat.mul_le_mul_right (k-2) hr)
      rw [two_mul,add_mul] at h2
      have h3 := Nat.mul_le_mul_right g (show 2 ≤ k-2 by omega)
      subst i
      simp only [zero_mul,add_zero]
      exact trim_two_right safe (by omega) hg (by omega)
    · have hx : 2 ≤ i*(k-2) := le_trans (show 2 ≤ k-2 by omega)
        (Nat.le_mul_of_pos_left _ (by omega))
      have hy := Nat.mul_le_mul_right g hx
      have ht := trim_two_left safe (by omega) hg
        (show b+i*(k-2)*g-2*g+(k-1)*g < size k by omega)
      rwa [Nat.sub_add_cancel (by omega : 2*g ≤ b+i*(k-2)*g)] at ht
  rw [decompose]
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum hi)

lemma columns (safe : Safe (size k) k f) (hk : 4 ≤ k)
    (hg : 0<g) (hb : b<g) (hr : 2 ≤ r) (hp : r*g=s) (hs : s ≤ k+1) :
    |∑ i ∈ range r, ap k f (b+i*g) s| ≤ (r:ℤ)*5 := by
  have hu := abs_le.mp (clipped safe hk hg hb hr (by omega : r*g ≤ k+1))
  have hl := abs_le.mp (ap_abs safe.sign (2*r) (b+r*(k-2)*g) g)
  have he : ap (r*k) f b g=ap (r*(k-2)) f b g+ap (2*r) f (b+r*(k-2)*g) g := by
    have h : r*k=r*(k-2)+2*r := by
      rw [mul_comm 2 r,← mul_add,Nat.sub_add_cancel (by omega : 2 ≤ k)]
    rw [h,ap,sum_range_add]
    simp only [ap,add_mul,add_assoc]
  have hx : |ap (r*k) f b g| ≤ (r:ℤ)*5 := by rw [abs_le];omega
  rw [mul_comm r k,decompose] at hx
  unfold ap at hx ⊢
  rw [sum_comm]
  have hi (j i : ℕ) : b+i*g+j*s=b+j*r*g+i*g := by rw [← hp];ring
  simpa only [hi] using hx

end Erdos176.Linear
