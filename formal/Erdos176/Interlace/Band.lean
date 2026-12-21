import Erdos176.Interlace.Margin
import Erdos176.Interlace.Translate

/-! Inner sites are convex combinations and later sites need a margin only at the terminal index. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def within (k L j : ℕ) (u : ℤ) := (j:ℤ)*(k+1) ≤ u ∧ u < ((L:ℤ)-1-j)*(k+1)

lemma early (ht : 1 ≤ t) (hk : t ≤ k+1)
    (hi : j+1 ≤ i) (hi' : i+j+1<L) (hv : j ≤ v) (hv' : v+j<L) :
    within k L j (pos k i v t) := by
  have h1 := mul_nonneg (show (0:ℤ) ≤ k+1-t by omega) (show (0:ℤ) ≤ v-j by omega)
  have h2 := mul_nonneg (show (0:ℤ) ≤ k+1-t by omega) (show (0:ℤ) ≤ L-1-j-v by omega)
  have h3 := mul_nonneg (show (0:ℤ) ≤ t by omega) (show (0:ℤ) ≤ i-j by omega)
  have h4 := mul_pos (show (0:ℤ) < t by omega) (show (0:ℤ) < L-1-j-i by omega)
  unfold within pos
  constructor <;> linarith only [h1,h2,h3,h4]

lemma late (ht : 1 ≤ t) (hl : L ≤ k) (hi : j+t ≤ i) (hi' : i+j+t<L) (hv : v<L) :
    within k L j (pos k i v (k+1+t)) := by
  have h1 := mul_nonneg (show (0:ℤ) ≤ i-j-t by omega) (show (0:ℤ) ≤ k+1 by omega)
  have h2 := mul_nonneg (show (0:ℤ) ≤ L-1-j-i-t by omega) (show (0:ℤ) ≤ k+1 by omega)
  have h3 := mul_nonneg (show (0:ℤ) ≤ t by omega) (show (0:ℤ) ≤ k+1+i-v by omega)
  have h4 := mul_pos (show (0:ℤ) < t by omega) (show (0:ℤ) < k+1-i+v by omega)
  unfold within pos
  push_cast
  constructor <;> linarith only [h1,h2,h3,h4]

lemma within_mask (hf : Fits k a L) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ)
    {z : ℤ} (hj : j<L) (hz : within k L j z) :
    move a (mask k j w f) z.toNat = move a f z.toNat := by
  have h0 := hf.small
  have h1 := hf.positive
  have he : (a:ℤ)+((L:ℤ)-1)*(k+1) ≤ ((k:ℤ)-1)*(k+1) := by
    have hh := hf.bound
    have hm : (a:ℤ)+((L-1:ℕ):ℤ)*(k+1)<(k:ℤ)^2 := by exact_mod_cast hh
    rw [Nat.cast_sub h1,Nat.cast_one] at hm
    linarith only [hm]
  have hx : (((k-1-j)*(k+1):ℕ):ℤ)=(k-1-j:ℤ)*(k+1) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : j ≤ k-1),Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast; rfl
  have hy : ((j*(k+1):ℕ):ℤ)=(j:ℤ)*(k+1) := by push_cast; rfl
  have hu : (a:ℤ)+z < (((k-1-j)*(k+1):ℕ):ℤ) := by linarith only [hz.2,he,hx]
  have hd : ((j*(k+1):ℕ):ℤ) ≤ z := hy.trans_le hz.1
  unfold move
  rw [mask,if_pos (by omega)]

lemma observed (hf : Fits k a L) (w u : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (d : ZMod (k+1))
    (hk : 5 ≤ k) (hi : edge L t i=0) (hv : edge L r v=0) (hr : j ≤ r) (ht : j+1 ≤ t)
    (b : ℕ) (l : ZMod (k+1) → Bool) (hb : ∀ z, valid (l z) b) (he : ∀ z, l z=true → j+b ≤ t) :
    role k u (move a (mask k j w f)) {d} b l i v = role k u (move a f) {d} b l i v := by
  have h1 := interior hi
  have h2 := interior hv
  have hx : within k L j (pos k i v (place k b (l (Grid.diff k i v)))) := by
    have hx := hb (Grid.diff k i v)
    have h3 := hx.1
    have h4 := hx.2.1
    unfold place
    split
    · rename_i h
      have := he _ h
      exact late h3 hf.small (by omega) (by omega) (by omega)
    exact early h3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hh := within_mask hf w f (by omega) hx
  simp only [role,Cycle.cost,discrepancy,hh]

end Erdos176.Interlace
