import Erdos176.Stability.Blocks

/-! An odd number of majority signs has nonzero sum in each interlaced group. -/
namespace Erdos176.Stability
open Finset Four
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

def vote (x : ℤ) := if 0 ≤ x then (1:ℤ) else -1

lemma vote_cost (x q : ℤ) (hx : |x| ≤ q) :
    q*|q*vote x-x| ≤ q^2-x^2 := by
  rw [abs_le] at hx
  unfold vote
  split
  · rw [mul_one,abs_of_nonneg (by omega)]
    nlinarith
  · rw [mul_neg,mul_one,abs_of_nonpos (by omega)]
    nlinarith

lemma odd_cost (r : ℕ) (ho : r%2=1) (g : ℕ → ℤ) (q : ℤ)
    (hq : 0 ≤ q) (hb : ∀ i, |g i| ≤ q) (hs : |∑ i ∈ range r, g i| ≤ (r:ℤ)*2) :
    q*(q-2*r) ≤ ∑ i ∈ range r, (q^2-g i^2) := by
  let e (i : ℕ) := vote (g i)
  have he : Period.Signs e := by
    intro i
    unfold e vote
    split <;> simp
  have ht := Period.sum_parity he r 0 1
  simp only [ap,mul_one,zero_add] at ht
  have hd : q-2*r ≤ |∑ i ∈ range r, (q*e i-g i)| := by
    rw [sum_sub_distrib,← mul_sum]
    rw [abs_le] at hs
    have hh : (∑ i ∈ range r, e i) ≤ -1 ∨ 1 ≤ (∑ i ∈ range r, e i) := by omega
    rcases hh with h|h
    · apply le_trans _ (neg_le_abs _)
      linarith only [mul_le_mul_of_nonneg_left h hq,hs.1]
    · apply le_trans _ (le_abs_self _)
      linarith only [mul_le_mul_of_nonneg_left h hq,hs.2]
  apply le_trans (mul_le_mul_of_nonneg_left (le_trans hd (abs_sum_le_sum_abs _ _)) hq)
  rw [mul_sum]
  exact sum_le_sum (fun i _ => vote_cost _ _ (hb i))

lemma divisor_loss (safe : Safe (k^2) k f) (hk : 2 ≤ k)
    (r s : ℕ) (hr : 2 ≤ r) (ho : r%2=1) (hs : 0<s) (hp : r*s=k+1) :
    (s:ℤ)*(k-1:ℤ)*(k-1-2*r:ℤ) ≤ ∑ i ∈ range (k+1), loss k f i := by
  have he : (∑ i ∈ range (k+1), loss k f i) =
      ∑ a ∈ range s, ∑ j ∈ range r, loss k f (a+j*s) := by
    conv => lhs; arg 1; arg 1; rw [←hp]
    rw [blocks,sum_comm]
    simp only [add_comm _ (_*s)]
  rw [he]
  have h (a : ℕ) (ha : a ∈ range s) :
      ((k:ℤ)-1)*(k-1-2*r:ℤ) ≤ ∑ j ∈ range r, loss k f (a+j*s) := by
    apply odd_cost r ho (fun i => ap (k-1) f (a+i*s) (k+1)) ((k:ℤ)-1) (by omega)
    · intro i
      simpa only [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] using
        Period.step_le safe.sign (k-1) (a+i*s) (k+1)
    · exact interlaced safe hk r s a hr hs hp (mem_range.mp ha)
  have hsum := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc] at hsum
  exact hsum

end Erdos176.Stability
