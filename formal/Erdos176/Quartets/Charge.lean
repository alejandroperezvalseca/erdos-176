import Erdos176.Quartets.Angles
import Erdos176.Interlace.Light

/-! Adjacent shifts have the same doubled column pair. Truncate only after adding both observations. -/
namespace Erdos176.Quartets
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def single (p m : ℤ) := 16*m+16*min (2*m) p
def shared (p m : ℤ) := 16*m+8*min (4*m) p

def bill (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  single ((k:ℤ)+1) (pairCount k h j f d) +
  shared ((k:ℤ)+1) (pairCount k h j f (step2 d)) +
  12*lossBoth k h (buffer j) j f d

lemma distribute (p x y m X Y T e r : ℤ)
    (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 ≤ m) (he : 0 ≤ e) (hr : 0 ≤ r)
    (ha : 2*X ≤ 4*(x+m)+e) (hb : 2*Y ≤ 4*(y+m)+r)
    (ht : 3*T ≤ 4*(X+Y)+8*min (X+Y) p) :
    6*T ≤ single p x+shared p m+12*e + (single p y+shared p m+12*r) := by
  have hc : 2*min (X+Y) p ≤
      2*min (2*x) p + 2*min (2*y) p + 2*min (4*m) p + e+r := by omega
  unfold single shared
  linarith only [ha,hb,ht,hc]

lemma adjacent (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (j : ℕ)
    {u : ZMod (k+1)} (hu : u+u=(h:ZMod (k+1))) (hd : d ∈ initial (model k h f))
    (he : d+u ∈ initial (model k h f)) :
    6*around (combined k h f) u h d ≤ bill k h j f d + bill k h j f (d+u) := by
  have h1 := charge_both safe hk hp (le_refl j) hd
  have h2 := charge_both safe hk hp (le_refl j) he
  have hs : step2 (d+u) = step2 d+h := by unfold step2;rw [add_add_add_comm,hu]
  unfold bill
  rw [hs,opposite_count hp] at h2 ⊢
  exact distribute _ _ _ _ _ _ _ _ _ (by omega) (pairCount_ge ..) (pairCount_ge ..)
    (pairCount_ge ..) (loss_pos safe.sign ..) (loss_pos safe.sign ..)
    h1 h2 (paired_quarter hp hu safe.sign d)

lemma cover (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hh : h%2=0) (j : ℕ) :
    6*(((k:ℤ)+1)^2-4) ≤ ∑ d ∈ initial (model k h f), bill k h j f d := by
  let u := ((h/2:ℕ):ZMod (k+1))
  have hu : u+u=(h:ZMod (k+1)) := by
    unfold u
    rw [← Nat.cast_add,show h/2+h/2=h by omega]
  have hx := from_adjacent hp hu (model_binary k h f) (model_anti hp f)
    (fun _ hd he => adjacent safe hk hp j hu hd he)
  have he := large_total safe (by omega)
  have hh' := second_total safe (by omega) hp
  simp only [combined,sum_add_distrib] at hx
  unfold amount at he hh'
  linarith only [hx,he,hh']

end Erdos176.Quartets
