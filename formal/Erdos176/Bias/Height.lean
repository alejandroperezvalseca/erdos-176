import Erdos176.Bias.Loss

/-! Keep the shorter margin for the second member of a crossing. -/
namespace Erdos176.Bias
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000
open Truncation
open Distinguished

lemma readings (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (j : ℕ) (hd : d ∈ initial (model k h f)) :
    blend (maincol k f) d + blend (second k h f) d ≤
    2*Truncation.fee k h j f d + 2*Truncation.fee k h j f (step2 d) + 9*lossBoth k h (buffer j) j f d := by
  have he := charge_both safe hk hp (le_refl j) hd
  have hu := loss_pos safe.sign h (buffer j) j d
  have hm := pairCount_ge f h j d
  have hn := pairCount_ge f h j (step2 d)
  unfold combined at he
  have hx : short (maincol k f) d + short (second k h f) d ≤
      2*min (6*pairCount k h j f d) (2*((k:ℤ)+1)) +
      2*min (6*pairCount k h j f (step2 d)) (2*((k:ℤ)+1)) +
      3*lossBoth k h (buffer j) j f d := by
    unfold short
    rw [Nat.cast_add,Nat.cast_one]
    omega
  have hv : limited (maincol k f) d + limited (second k h f) d ≤
      2*min (2*pairCount k h j f d) ((k:ℤ)+1)+2*min (2*pairCount k h j f (step2 d)) ((k:ℤ)+1)+
      lossBoth k h (buffer j) j f d := by
    unfold limited
    rw [Nat.cast_add,Nat.cast_one]
    omega
  unfold blend Truncation.fee due
  linarith only [hv,hx]

/-- The truncated change count before replacing each term by a multiple of the variance. -/
lemma fee_only (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1)
    (h0 : 2*imbalance (maincol k f) ≤ (k:ℤ)+1)
    (h1 : 2*imbalance (second k h f) ≤ (k:ℤ)+1) :
    ((k:ℤ)+1)^2-8-9*((buffer j:ℤ)+j+3)*((k:ℤ)+1)-4*((k:ℤ)+1)-
      18*((buffer j:ℤ)-j)*tiltMass (model k h f) ≤
      (∑ d ∈ initial (model k h f), Truncation.fee k h j f d)-Truncation.fee k h j f h := by
  let u := model k h f
  have hw : binary u := model_binary k h f
  have ha : anti u h := model_anti hp f
  have hg : binary (maincol k f) := fun _ => safe.sign _
  have hx := volume_bound hp hw ha hh hg (by
    simp only [Nat.cast_add,Nat.cast_one];exact large_total safe (by omega))
    (by simpa only [Nat.cast_add,Nat.cast_one] using h0)
  have hy := volume_bound hp hw ha hh (second_binary safe.sign k h) (by
    simp only [Nat.cast_add,Nat.cast_one];exact second_total safe (by omega) hp)
    (by simpa only [Nat.cast_add,Nat.cast_one] using h1)
  simp only [Nat.cast_add,Nat.cast_one] at hx hy
  have hd := distinguished hp hw ha
  have hu := gain_at hd (fun _ hd => readings safe hk hp j hd)
  simp only [sum_add_distrib,← mul_sum,twice hp hw ha hh f j] at hu
  have hv := loss safe (by omega) hp (by unfold buffer;omega : buffer j ≤ k-1)
    (by unfold buffer;omega : j ≤ buffer j)
  have he : Truncation.fee k h j f (step2 h) = Truncation.fee k h j f h := by
    rw [step2,double_h h hp]
    have hn := opposite_count (d:=0) (j:=j) (f:=f) hp
    rw [zero_add] at hn
    rw [Truncation.fee,Truncation.fee,hn]
  rw [he] at hu
  have hs : ((k:ℤ)+1)^2-8-9*((buffer j:ℤ)+j+3)*((k:ℤ)+1)-4*((k:ℤ)+1)-
      18*((buffer j:ℤ)-j)*tiltMass u ≤
      (∑ d ∈ initial u, Truncation.fee k h j f d)-Truncation.fee k h j f h := by
    dsimp only [u] at *
    linarith only [hx,hy,hu,hv,loss_pos (k:=k) safe.sign h (buffer j) j h,
      blend_top (maincol k f) h,blend_top (second k h f) h]
  exact hs

lemma paid (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1)
    (h0 : 2*imbalance (maincol k f) ≤ (k:ℤ)+1)
    (h1 : 2*imbalance (second k h f) ≤ (k:ℤ)+1) :
    bothLight k j+9*rate ((k:ℤ)+1) (2*j+2)*((buffer j:ℤ)-j)*
      (((k:ℤ)+1)-2*tiltMass (model k h f)) ≤
      27*((k:ℤ)+1)*variance k j f := by
  let u := model k h f
  have hw : binary u := model_binary k h f
  have ha : anti u h := model_anti hp f
  have hd := distinguished hp hw ha
  have hs := fee_only safe hk hp hh hj h0 h1
  have hc := gain_at hd (fun d _ => fee_le safe (by omega) hp hj d)
  rw [← mul_sum,← mul_sum,joint_sum hp hw ha] at hc
  have hz : 0 ≤ rate ((k:ℤ)+1) (2*j+2) := rate_ge (by omega) (by omega)
  have hg' := mul_le_mul_of_nonneg_left (special_le safe hp (by omega : 2*j<k))
    (show 0 ≤ 27*((k:ℤ)+1) by positivity)
  unfold bothLight
  linarith only [mul_le_mul_of_nonneg_left hs hz,hc,hg']


def top (k j : ℕ) :=
  ((k:ℤ)-4*j-3)*((k:ℤ)-1-2*j)*bothLight k j+
  9*rate ((k:ℤ)+1) (2*j+2)*((buffer j:ℤ)-j)*((k:ℤ)+1)*((k:ℤ)-4*j-3)^2

def bottom (k j : ℕ) :=
  27*((k:ℤ)+1)*((k:ℤ)-4*j-3)*((k:ℤ)-1-2*j)+
  9*rate ((k:ℤ)+1) (2*j+2)*((buffer j:ℤ)-j)

def price (k j : ℕ) := top k j / bottom k j

lemma lower (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1)
    (h0 : 2*imbalance (maincol k f) ≤ (k:ℤ)+1)
    (h1 : 2*imbalance (second k h f) ≤ (k:ℤ)+1) :
    price k j ≤ variance k j f := by
  have hr : 0 < (k:ℤ)-4*j-3 := by omega
  have hs : 0 < (k:ℤ)-1-2*j := by omega
  have hz : 0 ≤ rate ((k:ℤ)+1) (2*j+2) := rate_ge (by omega) (by omega)
  have ht : 0 ≤ (buffer j:ℤ)-j := by unfold buffer;omega
  have hf := mul_le_mul_of_nonneg_left (paid safe hk hp hh hj h0 h1) (mul_nonneg hr.le hs.le)
  have he := mul_le_mul_of_nonneg_left (biased safe (by omega) hp hh hj) (mul_nonneg hz ht)
  have hb : 0 < bottom k j := by unfold bottom;positivity
  have hw : top k j ≤ variance k j f * bottom k j := by
    unfold top bottom
    linarith only [hf,he]
  rw [price]
  exact (Int.ediv_le_ediv hb hw).trans (by rw [Int.mul_ediv_cancel _ hb.ne'])

#print axioms lower

end Erdos176.Bias
