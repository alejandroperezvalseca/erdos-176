import Erdos176.Four.Lengths
import Erdos176.Blocks

/-! Pair the long and short classes of step k+1 using step (k+1)/2. -/
namespace Erdos176.Four
open Finset
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

lemma ap_succ (l a d : ℕ) (f : ℕ → ℤ) :
    ap (l+1) f a d = ap l f a d + f (a+l*d) := by
  exact sum_range_succ _ _

lemma interlace (l a h : ℕ) (f : ℕ → ℤ) :
    ap (2*l) f a h = ap l f a (2*h) + ap l f (a+h) (2*h) := by
  induction l with
  | zero => simp [ap]
  | succ l ih =>
    rw [show 2*(l+1)=2*l+1+1 by omega,ap_succ,ap_succ,ih,ap_succ,ap_succ]
    rw [show a+2*l*h=a+l*(2*h) by ring, show a+(2*l+1)*h=a+h+l*(2*h) by ring]
    ring

lemma paired (safe : Safe n k f) (hk : 1 ≤ k) (a h : ℕ)
    (hh : 0 < h) (he : a+(k-1)*(2*h)<n) :
    |ap (k-1) f (a+h) (2*h)| ≤ 4 := by
  have h1 := abs_le.mp (safe.small a (2*h) (by omega) he)
  rw [show a+(k-1)*(2*h)=a+(k-1)*h+(k-1)*h by ring] at he
  have h2 := abs_le.mp (safe.small a h hh (by omega))
  have h3 := abs_le.mp (safe.small (a+(k-1)*h) h hh he)
  have heq : ap k f a (2*h) + ap (k-1) f (a+h) (2*h) =
      ap k f a h + ap k f (a+(k-1)*h) h - f (a+(k-1)*h) := by
    let l := k-1
    have e : k=l+1 := by unfold l; omega
    change ap k f a (2*h) + ap l f (a+h) (2*h) =
      ap k f a h + ap k f (a+l*h) h - f (a+l*h)
    rw [e,ap_succ,ap_succ (d:=h) (a:=a)]
    have him := split_ap l (l+1) a h f
    rw [show l+(l+1)=2*l+1 by omega,ap_succ,interlace] at him
    rw [show a+2*l*h=a+l*(2*h) by ring] at him
    linarith
  rw [abs_le]
  rcases safe.sign (a+(k-1)*h) with h1|h1 <;> omega

lemma extend (safe : Safe n k f) (a d : ℕ) (hd : 0 < d) (he : a+(k-1)*d < n) :
    |ap (k+1) f a d| ≤ 2 ∧ |ap (k+1+1) f a d| ≤ 3 := by
  have h1 := abs_le.mp (safe.small a d hd he)
  rw [ap_succ (k+1),ap_succ,abs_le,abs_le]
  rcases safe.sign (a+k*d) with h2|h2 <;>
    rcases safe.sign (a+(k+1)*d) with h3|h3 <;> omega

lemma count_next (safe : Safe n k f) (m : ℕ)
    (hk : k=2*m+1) (hm : 1 ≤ m) (hn : n=k^2+m) :
    (k:ℤ)^3-9*k-8 ≤ 2*tally n f (-1) (k+1) (k+1) := by
  let h := m+1
  have hp : k+1=2*h := by unfold h; omega
  have ht : h ≤ k+1 := by omega
  have he : n=(k-1)*(k+1)+h := by
    rw [hn,hk,show 2*m+1-1=2*m by omega]
    unfold h
    ring
  have hne : k ≤ n := by nlinarith
  have hd (r : ℕ) (hr : r<h) : r+(k-1)*(k+1) < n := by omega
  have hl (r : ℕ) (hr : r<h) : |ap (k-1+1) f r (k+1)| ≤ 1 := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact safe.small r (k+1) (by omega) (hd r hr)
  have hs (r : ℕ) (hr : h ≤ r) (hr' : r<k+1) : |ap (k-1) f r (k+1)| ≤ 4 := by
    have hev := hd (r-h) (by omega)
    rw [hp] at hev ⊢
    have hh := paired safe (by omega) (r-h) h (by omega) hev
    rwa [Nat.sub_add_cancel hr] at hh
  have hc := tally_bound safe.sign n (k+1) (k+1) (k-1) h (-1) 1 4
    (by omega) ht (by omega) (by omega) he (by decide) hl hs
  unfold cap h at hc
  rw [Nat.cast_sub (by omega : 1 ≤ k)] at hc
  push_cast at hc
  have hkm : (k:ℤ)=2*m+1 := by omega
  rw [hkm] at hc ⊢
  linarith only [hc]

end Erdos176.Four
