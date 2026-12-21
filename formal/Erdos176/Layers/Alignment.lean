import Erdos176.Layers.Reflected
import Erdos176.Layers.Forward
import Erdos176.Layers.Credit

/-! Cancellation between the direct and the reflected term of each off-diagonal entry. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Mirror (align)

def side (k j i : ℕ) (f : ℕ → ℤ) :=
  (height k i:ℤ)*((2:ℤ)*(min i j:ℕ)*variance k j f-saving k j i*balance k j f+termIn k j i f)

def entry (k i j : ℕ) (f : ℕ → ℤ) :=
  (if i=j then (k:ℤ)*height k j*variance k j f else 0)+side k j i f+side k i j f

lemma different (safe : Safe (k^2) k f) (hi : i < j) (hj : 4*(j+1) ≤ k+1)
    (hl : 0 < i) : align k i j f ≤ entry k i j f := by
  have hh := reflected safe hi.le hj hl
  have hs := forward safe (by omega) (by omega : j ≤ k) hi
  rw [align,sum_add_distrib]
  unfold bracket at hs
  simp only [entry,side,saving,termIn,if_neg hi.ne,if_neg (not_lt.mpr hi.le),
    if_pos hi,if_pos (And.intro hl hi),if_neg (show ¬(0 < j ∧ j < i) by omega),min_eq_left hi.le,
    min_eq_right hi.le]
  linarith only [hh,hs]

lemma diagonal (safe : Safe (k^2) k f) (hj : 4*(j+1) ≤ k+1) (hl : 0 < j) :
    align k j j f ≤ entry k j j f := by
  have hh := reflected safe le_rfl hj hl
  have hs := test_diag safe (by omega) (by omega : j ≤ k)
  rw [align,sum_add_distrib]
  simp only [entry,side,saving,termIn,lt_self_iff_false,and_false,if_false,if_true,min_self]
  simp only [sq] at hs
  linarith only [hh,hs]

lemma align_bound (safe : Safe (k^2) k f) (hm : 4*M ≤ k+1)
    (hi : i<M) (hj : j<M) (hl : 0 < i) (hl' : 0 < j) :
    align k i j f ≤ entry k i j f := by
  rcases lt_trichotomy i j with h|h|h
  · exact different safe h (by omega) hl
  · subst i; exact diagonal safe (by omega) hl'
  · rw [Mirror.swap (by omega)]
    have he : entry k i j f = entry k j i f := by
      simp only [entry,if_neg h.ne,if_neg (Ne.symm h.ne)]
      ring
    rw [he]
    exact different safe h (by omega) hl'

#print axioms align_bound

end Erdos176.Layers
