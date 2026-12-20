import Erdos176.Period.Lines
import Mathlib.Tactic.Positivity

/-! Four positions in a progression of length k+2.
All positions in this development start at zero. Counts are doubled. -/
namespace Erdos176.Four
open Finset
variable {n k : ℕ} {f : ℕ → ℤ}

structure Safe (n k : ℕ) (f : ℕ → ℤ) : Prop where
  sign : Period.Signs f
  small : ∀ a d : ℕ, 0 < d → a+(k-1)*d < n → |ap k f a d| ≤ 1

/-- Twice the indicator of agreement for e=1, disagreement for e=-1. -/
def pair (n : ℕ) (f : ℕ → ℤ) (e : ℤ) (s d a : ℕ) : ℤ :=
  if a+s*d < n then 1+e*f a*f (a+s*d) else 0

def row (n : ℕ) (f : ℕ → ℤ) (e : ℤ) (s d : ℕ) : ℤ :=
  ∑ a ∈ range n, pair n f e s d a

def tally (n : ℕ) (f : ℕ → ℤ) (e : ℤ) (s p : ℕ) : ℤ :=
  ∑ t ∈ range p, row n f e s (t+1)

def edge (n : ℕ) (f : ℕ → ℤ) (s d : ℕ) : ℤ :=
  ∑ a ∈ range d, pair n f 1 s d a

def border (n : ℕ) (f : ℕ → ℤ) (s p : ℕ) : ℤ :=
  ∑ t ∈ range p, edge n f s (t+1)

lemma pair_bounds (hf : Period.Signs f) (n s d a : ℕ) :
    0 ≤ pair n f 1 s d a ∧ pair n f 1 s d a ≤ 2 := by
  unfold pair
  split
  · rcases hf a with e|e <;> rcases hf (a+s*d) with h|h <;> rw [e,h] <;> decide
  · decide

lemma pair_signs (x y z w : ℤ) (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1)
    (hz : z=1 ∨ z= -1) (hw : w=1 ∨ w= -1) (hl : -2 ≤ x+y-z-w) (hu : x+y-z-w ≤ 2) :
    1+(-1)*x*w+(1+(-1)*y*z) ≤ 1+1*x*z+(1+1*y*w) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;> omega

lemma four_signs (safe : Safe n k f) (hk : 1 ≤ k)
    (a d : ℕ) (hd : 0 < d) (he : a+(k+1)*d < n) :
    pair n f (-1) (k+1) d a + pair n f (-1) (k-1) d (a+d) ≤
      pair n f 1 k d a + pair n f 1 k d (a+d) := by
  have e : (k-1)*d+d=k*d := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk]
  have e1 : a+d+(k-1)*d=a+k*d := by omega
  have e2 : a+d+k*d=a+(k+1)*d := by ring
  have h0 := abs_le.mp (safe.small a d hd (by omega))
  have h2 := abs_le.mp (safe.small (a+d+d) d hd (by omega))
  have h3 := Period.step_move k a d f
  have h4 := Period.step_move k (a+d) d f
  rw [e2] at h4
  simp only [pair,e1,e2, if_pos he, if_pos (show a+k*d<n by omega)]
  exact pair_signs _ _ _ _ (safe.sign a) (safe.sign (a+d)) (safe.sign (a+k*d))
    (safe.sign (a+(k+1)*d)) (by omega) (by omega)

def fits (n s d a : ℕ) : ℤ := if a+s*d<n then 1 else 0

lemma pointwise (safe : Safe n k f) (hk : 1 ≤ k) (a d : ℕ) (hd : 0 < d) :
    pair n f (-1) (k+1) d a + pair n f (-1) (k-1) d (a+d) ≤
      pair n f 1 k d a + pair n f 1 k d (a+d) +
        2*(fits n k d a - fits n (k+1) d a) := by
  have e : (k-1)*d+d=k*d := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk]
  have e1 : a+d+(k-1)*d=a+k*d := by omega
  have e2 : a+d+k*d=a+(k+1)*d := by ring
  by_cases he : a+(k+1)*d<n
  · simpa only [fits, if_pos he, if_pos (show a+k*d<n by omega), sub_self,
      mul_zero,add_zero] using four_signs safe hk a d hd he
  have h := (pair_bounds safe.sign n k d a).1
  unfold pair at h
  simp only [pair,fits,e1,e2,if_neg he]
  by_cases hb : a+k*d<n
  · simp only [if_pos hb] at h ⊢
    have hh := (pair_bounds safe.sign n (k-1) d (a+d)).1
    rw [pair,e1,if_pos hb] at hh
    linarith
  · simp [hb]

end Erdos176.Four
