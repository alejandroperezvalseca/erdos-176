import Erdos176.Stability.Parameter

/-! Interlace r short columns. The resulting progression splits into r consecutive blocks of length k-1. -/
namespace Erdos176.Stability
open Finset Four
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

lemma decompose (m u a d : ℕ) (f : ℕ → ℤ) :
    ap (m*u) f a d = ∑ j ∈ range m, ap u f (a+j*u*d) d := by
  unfold ap
  rw [blocks]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [show a+(j*u+i)*d=a+j*u*d+i*d by ring]

lemma short_right (safe : Safe n k f) (hk : 1 ≤ k)
    (a d : ℕ) (hd : 0<d) (he : a+(k-1)*d<n) :
    |ap (k-1) f a d| ≤ 2 := by
  have hh := abs_le.mp (safe.small a d hd he)
  have he1 := ap_succ (k-1) a d f
  rw [Nat.sub_add_cancel hk] at he1
  rw [abs_le]
  rcases safe.sign (a+(k-1)*d) with g|g <;> omega

lemma short_left (safe : Safe n k f) (hk : 1 ≤ k)
    (a d : ℕ) (hd : 0<d) (he : a+(k-1)*d<n) :
    |ap (k-1) f (a+d) d| ≤ 2 := by
  have hh := abs_le.mp (safe.small a d hd he)
  have he1 := ap_succ (k-1) a d f
  rw [Nat.sub_add_cancel hk,← Period.step_move] at he1
  rw [abs_le]
  rcases safe.sign a with g|g <;> omega

lemma interlaced (safe : Safe (k^2) k f) (hk : 2 ≤ k)
    (r s a : ℕ) (hr : 2 ≤ r) (hs : 0<s) (hp : r*s=k+1) (ha : a<s) :
    |∑ i ∈ range r, ap (k-1) f (a+i*s) (k+1)| ≤ (r:ℤ)*2 := by
  have h0 := width_square (show 1 ≤ k by omega)
  have hq : a+r*(k-1)*s ≤ k^2 + a := by
    rw [show r*(k-1)*s=(k-1)*(k+1) by rw [← hp]; ring]
    omega
  have ec : a+r*(k-1)*s ≤ k^2+s-1 := by omega
  have hblock (j : ℕ) (hj : j ∈ range r) :
      |ap (k-1) f (a+j*(k-1)*s) s| ≤ 2 := by
    rw [mem_range] at hj
    have hc := Nat.mul_le_mul_right s (Nat.mul_le_mul_right (k-1)
      (show j+1 ≤ r by omega))
    rw [Nat.succ_mul,add_mul] at hc
    by_cases hz : j=0
    · subst j
      simp only [zero_mul,add_zero]
      have h1 := Nat.mul_le_mul_right s (Nat.mul_le_mul_right (k-1) hr)
      rw [two_mul,add_mul] at h1
      have h2 := Nat.mul_le_mul_right s (show 1 ≤ k-1 by omega)
      rw [one_mul] at h2
      exact short_right safe (by omega) a s hs (by omega)
    · have h1 : 1 ≤ j*(k-1) := Nat.mul_pos (by omega) (by omega)
      have h2 := Nat.mul_le_mul_right s h1
      rw [one_mul] at h2
      have he1 : a+j*(k-1)*s-s+(k-1)*s<k^2 := by omega
      have hh := short_left safe (by omega) _ s hs he1
      rwa [Nat.sub_add_cancel (by omega : s ≤ a+j*(k-1)*s)] at hh
  have hx : |ap (r*(k-1)) f a s| ≤ (r:ℤ)*2 := by
    rw [decompose]
    apply le_trans (abs_sum_le_sum_abs _ _)
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hblock
  rw [mul_comm r (k-1),decompose] at hx
  unfold ap at hx ⊢
  rw [sum_comm]
  have hi (j i : ℕ) : a+i*s+j*(k+1) = a+j*r*s+i*s := by rw [← hp]; ring
  simpa only [hi] using hx

end Erdos176.Stability
