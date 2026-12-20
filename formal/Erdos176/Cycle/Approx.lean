import Erdos176.Cycle.Cyclic
import Erdos176.Stability.Votes

/-! Choose the closer of two assignments of opposite signs to a pair of columns. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

def col (k : ℕ) (f : ℕ → ℤ) (i : ℕ) := ap (k-1) f i (k+1)

def best (k h : ℕ) (f : ℕ → ℤ) (i : ℕ) := vote (col k f i-col k f (h+i))

def model (k h : ℕ) (f : ℕ → ℤ) (z : ZMod (k+1)) :=
  if z.val<h then best k h f z.val else -best k h f (z.val-h)

def discrepancy (w : ZMod p → ℤ) (f : ℕ → ℤ) (x : ℕ) :=
  gap (f x) (w (x:ZMod p))

def distance (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) :=
  ∑ x ∈ range ((k-1)*(k+1)), discrepancy w f x

def misses (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (i : ℕ) :=
  ∑ c ∈ range (k-1), discrepancy w f (c*(k+1)+i)

lemma model_binary (k h : ℕ) (f : ℕ → ℤ) : binary (model k h f) := by
  intro z
  unfold model best vote sign
  split <;> split <;> norm_num

lemma at_first {h : ℕ} (hp : k+1=2*h) (i : ℕ) (hi : i<h) :
    model k h f i = best k h f i := by
  unfold model
  rw [val_cast _ (by omega),if_pos hi]

lemma at_second {h : ℕ} (hp : k+1=2*h) (i : ℕ) (hi : i<h) :
    model k h f ((h+i:ℕ):ZMod (k+1)) = -best k h f i := by
  unfold model
  rw [val_cast _ (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

lemma model_anti {h : ℕ} (hp : k+1=2*h) (f : ℕ → ℤ) : anti (model k h f) h := by
  intro z
  have hh := ZMod.val_lt z
  have h1 (i : ℕ) (hi : i<h) :
      model k h f ((i:ZMod (k+1)) + h) = -model k h f (i:ZMod (k+1)) := by
    rw [at_first hp i hi, add_comm, ← Nat.cast_add, at_second hp i hi]
  by_cases hz : z.val<h
  · simpa only [ZMod.natCast_zmod_val] using h1 z.val hz
  · have he : z = ((z.val-h:ℕ):ZMod (k+1))+(h:ZMod (k+1)) := by
      rw [← Nat.cast_add,Nat.sub_add_cancel (by omega),ZMod.natCast_zmod_val]
    rw [he,add_assoc,double_h h hp,add_zero,h1 _ (by omega),neg_neg]

lemma distance_split (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) :
    distance k w f = ∑ i ∈ range (k+1), misses k w f i := by
  unfold distance misses
  rw [blocks,sum_comm]

lemma misses_eq {w : ZMod (k+1) → ℤ} (hf : Period.Signs f)
    (hw : binary w) (hk : 1 ≤ k) (i : ℕ) :
    2*misses k w f i = ((k:ℤ)-1)-w i*col k f i := by
  have he (c : ℕ) : 2*discrepancy w f (c*(k+1)+i) =
      1-w i*f (i+c*(k+1)) := by
    have hc : ((c*(k+1)+i:ℕ):ZMod (k+1)) = (i:ZMod (k+1)) := by
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]
    rw [discrepancy,hc,gap_id (hf _) (hw _),add_comm _ i,mul_comm (w i)]
  unfold misses col ap
  rw [mul_sum]
  simp only [he,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hk,
    Nat.cast_one,mul_one,← mul_sum]

lemma vote_optimal (x y q : ℤ) (hx : |x| ≤ q) (hy : |y| ≤ q) (hs : |x+y| ≤ 4) :
    q*(2*q-vote (x-y)*x+vote (x-y)*y) ≤ (q^2-x^2)+(q^2-y^2)+8 := by
  have h1 := abs_le.mp hx
  have h2 := abs_le.mp hy
  have h3 := abs_le.mp hs
  have h4 : (x+y)^2 ≤ 16 := by nlinarith
  unfold vote
  split
  · have he := mul_nonneg (show 0 ≤ x-y by omega) (show 0 ≤ 2*q-(x-y) by omega)
    linarith only [he,h4]
  · have he := mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ 2*q-(y-x) by omega)
    linarith only [he,h4]

end Erdos176.Cycle
