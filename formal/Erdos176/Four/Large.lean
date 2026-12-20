import Erdos176.Four.Interlace
import Erdos176.Four.Border

/-! The three partitions give incompatible bounds for an avoiding word. -/
namespace Erdos176.Four
open Finset
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

lemma count_same (safe : Safe n k f) (m : ℕ)
    (hk : k=2*m+1) (hm : 1 ≤ m) (hn : n=k^2+m) :
    2*tally n f 1 k (k+1) ≤ (k:ℤ)^3-k^2+k-1 := by
  have he : n=k*k+m := by rw [hn,sq]
  have hne : k+1 ≤ n := by nlinarith
  have hd (r : ℕ) (hr : r<k) : r+(k-1)*k < n := by
    rw [Nat.sub_mul,one_mul]
    omega
  have hl (r : ℕ) (hr : r<m) : |ap (k+1) f r k| ≤ 2 :=
    (extend safe r k (by omega) (hd r (by omega))).1
  have hs (r : ℕ) (_ : m ≤ r) (hr' : r<k) : |ap k f r k| ≤ 1 :=
    safe.small r k (by omega) (hd r hr')
  have hc := tally_bound safe.sign n k (k+1) k m 1 2 1
    (by omega) (by omega) (by omega) hne he (by decide) hl hs
  unfold cap at hc
  have hkm : (k:ℤ)=2*m+1 := by omega
  rw [hkm] at hc ⊢
  linarith only [hc]

lemma count_prev (safe : Safe n k f) (m : ℕ)
    (hk : k=2*m+1) (hm : 1 ≤ m) (hn : n=k^2+m) :
    (k:ℤ)^3+2*k^2-5*k+2 ≤ 2*tally n f (-1) (k-1) (k+1) := by
  have he : n=(k+1)*(k-1)+(m+1) := by
    rw [hn,hk,show 2*m+1-1=2*m by omega]
    ring
  have hne : k+1+1 ≤ n := by nlinarith
  have hd (r : ℕ) (hr : r<k-1) : r+(k-1)*(k-1) < n := by
    have hh : (k+1)*(k-1)=(k-1)*(k-1)+2*(k-1) := by
      rw [← add_mul,show k-1+2=k+1 by omega]
    omega
  have hl (r : ℕ) (hr : r<m+1) : |ap (k+1+1) f r (k-1)| ≤ 3 :=
    (extend safe r (k-1) (by omega) (hd r (by omega))).2
  have hs (r : ℕ) (_ : m+1 ≤ r) (hr' : r<k-1) : |ap (k+1) f r (k-1)| ≤ 2 :=
    (extend safe r (k-1) (by omega) (hd r hr')).1
  have hc := tally_bound safe.sign n (k-1) (k+1) (k+1) (m+1) (-1) 3 2
    (by omega) (by omega) (by omega) hne he (by decide) hl hs
  unfold cap at hc
  rw [Nat.cast_sub (by omega : 1 ≤ k)] at hc
  push_cast at hc
  have hkm : (k:ℤ)=2*m+1 := by omega
  rw [hkm] at hc ⊢
  linarith only [hc]

lemma impossible (safe : Safe n k f) (m : ℕ) (hk : k=2*m+1)
    (hbig : 33 ≤ k) (hn : n=k^2+m) : False := by
  have hm : 1 ≤ m := by omega
  have h1 := count_prev safe m hk hm hn
  have h2 := count_same safe m hk hm hn
  have h3 := count_next safe m hk hm hn
  have hb : m+(k-1)*k ≤ n := by
    rw [hn,sq]
    have := Nat.mul_le_mul_right k (Nat.sub_le k 1)
    omega
  have h4 := border_lower safe m (k-1) hk (by omega)
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)) m) hb)
  have h5 := border_lower safe m k hk (by omega) hb
  have h6 := upper safe (by omega) (k+1)
  push_cast at h6
  have h7 : (k:ℤ)^2-32*k-9 ≤ 0 := by
    have ee : 4*(m:ℤ)*(m-1) = ((k:ℤ)-1)*(k-3) := by
      rw [show (k:ℤ)=2*m+1 by omega]
      ring
    linarith only [h1,h2,h3,h4,h5,h6,ee]
  have h8 : 33 ≤ (k:ℤ) := by omega
  nlinarith only [h7,h8]

theorem large_odd (k : ℕ) (hk : 33 ≤ k) (ho : k%2=1) (f : ℕ → ℤ)
    (hf : Period.Signs f) :
    ∃ a d : ℕ, 0 < d ∧ a+(k-1)*d < k^2+k/2 ∧ 2 ≤ |ap k f a d| := by
  by_contra hb
  have hs : Safe (k^2+k/2) k f := by
    refine ⟨hf,?_⟩
    intro a d hd he
    have hh : ¬ 2 ≤ |ap k f a d| := fun h => hb ⟨a,d,hd,he,h⟩
    omega
  exact impossible hs (k/2) (by omega) hk rfl

end Erdos176.Four
#print axioms Erdos176.Four.large_odd
