import Erdos176.Distinguished.Pair

/-! Pay directly for the two columns at the half-period shift. -/
namespace Erdos176.Distinguished
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000
open Truncation

lemma gain_at {α : Type} {S : Finset α} {x : α} {g h : α → ℤ}
    (hx : x ∈ S) (hh : ∀ i ∈ S, g i ≤ h i) :
    (∑ i ∈ S, g i)+h x ≤ (∑ i ∈ S, h i)+g x := by
  have he := single_le_sum (f:=fun i => h i-g i)
    (fun i hi => sub_nonneg.mpr (hh i hi)) hx
  rw [sum_sub_distrib] at he
  linarith only [he]

lemma blend_top (G : ZMod (k+1) → ℤ) (d : ZMod (k+1)) :
    blend G d ≤ 8*((k:ℤ)+1) := by
  unfold blend limited short
  push_cast
  omega

def bothLight (k j : ℕ) :=
  rate ((k:ℤ)+1) (2*j+2) *
    (((k:ℤ)+1)^2-8-9*(2*(buffer j:ℤ)+3)*((k:ℤ)+1)-4*((k:ℤ)+1))+
    27*((k:ℤ)+1)*special k j

lemma light (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1)
    (h0 : 2*imbalance (maincol k f) ≤ (k:ℤ)+1)
    (h1 : 2*imbalance (second k h f) ≤ (k:ℤ)+1) :
    bothLight k j ≤
      27*((k:ℤ)+1)*variance k j f := by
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
  have hu := gain_at hd (fun _ hd => two_grids safe hk hp j hd)
  simp only [sum_add_distrib,← mul_sum,twice hp hw ha hh f j] at hu
  have hv := plain safe (by omega) hp (by unfold buffer;omega : buffer j ≤ k-1)
  have he : Truncation.fee k h j f (step2 h) = Truncation.fee k h j f h := by
    rw [step2,double_h h hp]
    have hn := opposite_count (d:=0) (j:=j) (f:=f) hp
    rw [zero_add] at hn
    rw [Truncation.fee,Truncation.fee,hn]
  rw [he] at hu
  have hs : ((k:ℤ)+1)^2-8-9*(2*(buffer j:ℤ)+3)*((k:ℤ)+1)-4*((k:ℤ)+1) ≤
      (∑ d ∈ initial u, Truncation.fee k h j f d)-Truncation.fee k h j f h := by
    dsimp only [u] at *
    linarith only [hx,hy,hu,hv,loss_pos (k:=k) safe.sign h (buffer j) (buffer j) h,
      blend_top (maincol k f) h,blend_top (second k h f) h]
  have hc := gain_at hd (fun d _ => fee_le safe (by omega) hp hj d)
  rw [← mul_sum,← mul_sum,joint_sum hp hw ha] at hc
  have hz : 0 ≤ rate ((k:ℤ)+1) (2*j+2) := rate_ge (by omega) (by omega)
  have hg' := mul_le_mul_of_nonneg_left (special_le safe hp (by omega : 2*j<k))
    (show 0 ≤ 27*((k:ℤ)+1) by positivity)
  unfold bothLight
  linarith only [mul_le_mul_of_nonneg_left hs hz,hc,hg']

#print axioms light

end Erdos176.Distinguished
