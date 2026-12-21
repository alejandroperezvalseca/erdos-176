import Erdos176.Interlace.Limiting
import Erdos176.Interlace.ReadAll

/-! The two grids read complementary columns at every initial shift. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def buffer (j : ℕ) := j-2+3

lemma first_origin (k : ℕ) (f : ℕ → ℤ) :
    agrees k (move 0 f) (maincol k f) := by
  intro i hi
  rw [maincol,val_cast i (by omega),Grid.diagonal,move,zero_add]

lemma initial0 (safe : Safe (k^2) k f) (hk : 5 ≤ k)
    (hj : j ≤ r) (hd : d ∈ initial (model k h f)) :
    2*delta (maincol k f) d ≤ 4*(errors k h j f d + errors k h j f (step2 d)) +
      feeFor k 0 (buffer j) r f (model k h f) (maincol k f) d := by
  have he : translate 0 (model k h f)=model k h f := by ext; simp [translate]
  have hx := initial_charge (h:=h) (d:=d) safe (zero_fits (k:=k) (by omega)) hk (Nat.zero_le k)
    (fun _ => safe.sign _) (first_origin k f) (by unfold buffer;omega : 3 ≤ buffer j)
    (by unfold buffer;omega) hj (by rw [he];exact hd)
  simpa only [Nat.cast_zero,add_zero] using hx

lemma initial1 (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hj : j ≤ r) (hd : d ∈ initial (model k h f)) :
    2*delta (second k h f) d ≤ 4*(errors k h j f (d+h) + errors k h j f (step2 d+h)) +
      feeFor (k-1) h (buffer j) r f (model k h f) (second k h f) d := by
  refine initial_charge safe (half_fits (by omega) hp) hk (by omega)
    (second_binary safe.sign k h) (shifted_agrees k h f)
    (by unfold buffer;omega) (by unfold buffer;omega) hj ?_
  rwa [initial_translate (model_anti hp f)]

def pairCount (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  errors k h j f d + errors k h j f (d+h)

def combined (k h : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  delta (maincol k f) d + delta (second k h f) d

lemma pairCount_ge (f : ℕ → ℤ) (h j : ℕ) (d : ZMod (k+1)) :
    0 ≤ pairCount k h j f d := add_nonneg (misses_nonneg ..) (misses_nonneg ..)

lemma charge_both (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hj : j ≤ r) (hd : d ∈ initial (model k h f)) :
    2*combined k h f d ≤ 4*(pairCount k h j f d + pairCount k h j f (step2 d)) +
      lossBoth k h (buffer j) r f d := by
  unfold combined pairCount lossBoth
  linarith only [initial0 safe hk hj hd,initial1 safe hk hp hj hd]

end Erdos176.Interlace
