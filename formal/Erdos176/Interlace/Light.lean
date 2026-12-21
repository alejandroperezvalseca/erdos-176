import Erdos176.Interlace.Paired

/-! Two light diagonals force a large charge on the paired columns. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

lemma clipped_both (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (j : ℕ) (hd : d ∈ initial (model k h f)) :
    limited (maincol k f) d + limited (second k h f) d ≤
    2*units k h j f d + 2*units k h j f (step2 d) + lossBoth k h (buffer j) (buffer j) f d := by
  have he := charge_both safe hk hp (by unfold buffer;omega : j ≤ buffer j) hd
  have hu := loss_pos safe.sign h (buffer j) (buffer j) d
  have hm := pairCount_ge f h j d
  have hn := pairCount_ge f h j (step2 d)
  unfold combined at he
  unfold units limited
  rw [Nat.cast_add,Nat.cast_one]
  omega

lemma opposite_count (hp : k+1=2*h) (f : ℕ → ℤ) (j : ℕ) (d : ZMod (k+1)) :
    pairCount k h j f (d+h) = pairCount k h j f d := by
  unfold pairCount
  rw [add_assoc,double_h h hp,add_zero,add_comm]

lemma doubles_cost (hp : k+1=2*h) (hw : binary w) (ha : anti w h) (hh : h%2=1)
    (f : ℕ → ℤ) (j : ℕ) :
    (∑ d ∈ initial w, units k h j f (step2 d)) = ∑ d ∈ initial w, units k h j f d := by
  have he := odd_even_split hp hw ha hh (units k h j f)
  have ht := half_split hp (initial_sep hp hw ha) (count_initial hp hw ha) (units k h j f)
  have hu (d : ZMod (k+1)) : units k h j f (d+h) = units k h j f d := by
    rw [units,opposite_count hp];rfl
  simp_rw [hu] at he ht
  rw [doubles,sum_image (inj_initial hp hw ha)] at he
  linarith only [he,ht]

lemma light_price (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1)
    (h0 : 2*imbalance (maincol k f) ≤ (k:ℤ)+1)
    (h1 : 2*imbalance (second k h f) ≤ (k:ℤ)+1) :
    gamma ((k:ℤ)+1) (2*j+2) * (((k:ℤ)+1)^2-9-9*(2*(buffer j:ℤ)+3)*((k:ℤ)+1)) ≤
      18*((k:ℤ)+1)*variance k j f := by
  let u := model k h f
  have hw : binary u := model_binary k h f
  have ha : anti u h := model_anti hp f
  have hg : binary (maincol k f) := fun _ => safe.sign _
  have hx := light hp hw ha hh hg (by
    simp only [Nat.cast_add,Nat.cast_one];exact large_total safe (by omega))
    (by simpa only [Nat.cast_add,Nat.cast_one] using h0)
  have hy := light hp hw ha hh (second_binary safe.sign k h) (by
    simp only [Nat.cast_add,Nat.cast_one];exact second_total safe (by omega) hp)
    (by simpa only [Nat.cast_add,Nat.cast_one] using h1)
  simp only [Nat.cast_add,Nat.cast_one,volume] at hx hy
  have hu := sum_le_sum (s:=initial u) (fun d hd => clipped_both safe hk hp j hd)
  simp only [sum_add_distrib,← mul_sum,doubles_cost hp hw ha hh f j] at hu
  have hv := plain safe (by omega) hp (by unfold buffer;omega : buffer j ≤ k-1)
  have hs : ((k:ℤ)+1)^2-9-9*(2*(buffer j:ℤ)+3)*((k:ℤ)+1) ≤
      9*∑ d ∈ initial u, units k h j f d := by
    dsimp only [u] at *
    linarith only [hx,hy,hu,hv]
  have hc := sum_le_sum (s:=initial u) fun d _ => price_one safe (by omega) hp hj d
  rw [← mul_sum,← mul_sum,joint_sum hp hw ha] at hc
  have hz : 0 ≤ gamma ((k:ℤ)+1) (2*j+2) := gamma_nonneg (by omega) (by omega)
  linarith only [mul_le_mul_of_nonneg_left hs hz,hc]

end Erdos176.Interlace
