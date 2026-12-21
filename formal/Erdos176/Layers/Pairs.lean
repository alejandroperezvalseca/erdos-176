import Erdos176.Layers.Coefficients
import Erdos176.Orbit.Variance

/-! Weights of a pair of columns and the effect of deleting its two outer rows. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Grid Cap Interior Trim Interlace Distinguished
variable {d : ZMod (k+1)} {g : Choice} {w floors : ℕ → ℤ}

def group (k h : ℕ) (f : ℕ → ℤ) := initial (model k h f)

def readPair (u : Row) (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  u.score |column k j f d.val| + u.score |column k j f (d+(h:ZMod (k+1))).val|

def count (k h : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) (j : ℕ) :=
  (pairCount k h j f d).toNat

lemma as_int (f : ℕ → ℤ) (h j : ℕ) (d : ZMod (k+1)) :
    (count k h f d j:ℤ)=pairCount k h j f d := Int.toNat_of_nonneg (pairCount_ge ..)

lemma error_eq (hf : Period.Signs f) (h : ℕ) (hj : 2*j < k) (d : ZMod (k+1)) :
    2*errors k h j f d = (height k j:ℤ)-model k h f d.val*column k j f d.val :=
  misses_in (model_binary k h f) hf hj (ZMod.val_lt d)

lemma one_delete (hf : Period.Signs f) (h : ℕ) (hj : 2*(j+1) < k) (d : ZMod (k+1)) :
    errors k h (j+1) f d ≤ errors k h j f d ∧
      errors k h j f d ≤ errors k h (j+1) f d+2 := by
  have he := error_eq hf h (by omega : 2*j < k) d
  have ht := error_eq hf h hj d
  have hh : height k j=height k (j+1)+2 := by unfold height;omega
  rw [hh,Center.shorten hj] at he
  rcases model_binary k h f d.val with hs|hs <;>
    rcases at_sign hf (cell k j d.val 0) with hu|hu <;>
    rcases at_sign hf (cell k j d.val (height k (j+1)+1)) with hv|hv <;>
    rw [hs] at ht <;> rw [hu,hv,hs] at he <;> push_cast at he <;> omega

lemma two_delete (hf : Period.Signs f) (h : ℕ) (hj : 2*(j+1) < k) (d : ZMod (k+1)) :
    count k h f d (j+1) ≤ count k h f d j ∧ count k h f d j ≤ count k h f d (j+1)+4 := by
  have he := one_delete hf h hj d
  have ht := one_delete hf h hj (d+h)
  unfold count pairCount
  omega

lemma abs_read (hf : Period.Signs f) (h : ℕ) (hj : 2*j < k) (d : ZMod (k+1)) :
    |column k j f d.val| = |(height k j:ℤ)-2*errors k h j f d| := by
  rw [error_eq hf h hj d,sub_sub_cancel,abs_mul]
  rcases model_binary k h f d.val with he|he <;> rw [he] <;> simp

lemma span_eq (g : Choice) (w : ℕ → ℤ) (hj : 2*j < k) :
    (row g k w j).span = (height k j:ℤ) := by
  rw [height_int hj]
  unfold row Row.span
  dsimp only
  push_cast
  ring

lemma pair_row (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) (hj : 2*j < k)
    (u : Row) (hu : u.j=j) (hs : u.span=(height k j:ℤ)) (d : ZMod (k+1)) :
    u.entry (count k h f d j) ≤ readPair u k h j f d -
      u.mult*u.due (pairCount k h j f d) := by
  obtain ⟨_,hz,hm,_⟩ := skew_bounds safe hk hp hj d
  have he := entry_le u (count k h f d j) (skewCount k h j f d) (by rw [hu];exact hz)
    (by rw [as_int];exact hm)
  rw [as_int,hs] at he
  rw [readPair,abs_read safe.sign h hj d,abs_read safe.sign h hj (d+h),add_comm]
  rw [show (height k j:ℤ)-pairCount k h j f d+skewCount k h j f d=
      (height k j:ℤ)-2*errors k h j f (d+h) by unfold pairCount skewCount;ring,
    show (height k j:ℤ)-pairCount k h j f d-skewCount k h j f d=
      (height k j:ℤ)-2*errors k h j f d by unfold pairCount skewCount;ring] at he
  exact he

lemma pair_le (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) (hj : 2*j < k)
    (g : Choice) (w : ℕ → ℤ) (d : ZMod (k+1)) :
    (row g k w j).entry (count k h f d j) ≤ readPair (row g k w j) k h j f d -
      w j*(row g k w j).due (pairCount k h j f d) :=
  pair_row safe hk hp hj (row g k w j) rfl (span_eq g w hj) d

lemma exceptional_row (safe : Safe (k^2) k f) (hp : k+1=2*h) (hj : 2*j < k)
    (u : Row) (hu : u.j=j) :
    u.distinctive ≤ readPair u k h j f h := by
  have he := a_step safe (by omega)
  have ht := b_step safe (by omega) hp
  have h0 := Odd.shorten_estimate safe.sign hj 0
  have h1 := Odd.shorten_estimate safe.sign hj h
  rw [abs_le] at he ht h0 h1
  have bound (b a : ℕ) (hu : |column k j f b| ≤ (a:ℤ)) :
      least (fun t => u.score t) a ≤ u.score |column k j f b| := by
    rw [← Int.natCast_natAbs] at hu
    simpa only [Int.natCast_natAbs] using
      least_le (fun t => u.score t) (show (column k j f b).natAbs ≤ a by omega)
  rw [readPair,double_h h hp,ZMod.val_zero,val_cast h (by omega),add_comm,Row.distinctive,hu]
  exact add_le_add (bound 0 (2*j+2) (by rw [abs_le];omega))
    (bound h (2*j+4) (by rw [abs_le];omega))

lemma exceptional (safe : Safe (k^2) k f) (hp : k+1=2*h) (hj : 2*j < k)
    (g : Choice) (w : ℕ → ℤ) :
    (row g k w j).distinctive ≤ readPair (row g k w j) k h j f h :=
  exceptional_row safe hp hj (row g k w j) rfl

end Erdos176.Layers
