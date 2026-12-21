import Erdos176.Sectors.Odd
import Erdos176.Orbit.Variance

/-! Only even residues pay the shared part of the quartet charge. -/
namespace Erdos176.Sectors
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {D a : ℕ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

open Orbit Quartets

def combinedBill (p m : ℤ) :=
  4*m + 4*min (2*m) p + max (8*m+4*min (4*m) p) (16*m)

def evenCost (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  if d.val%2=0 then shared ((k:ℤ)+1) (remCount k h j f d) else 0

def extra (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  evenCost k h j f d + 64*oddErrors k h j f d

lemma pair (hp : k+1=2*h) (hh : h%2=0) (f : ℕ → ℤ) (j : ℕ)
    (d : ZMod (k+1)) (hd : d ∈ initial w) :
    Quartets.single ((k:ℤ)+1) (remCount k h j f d) + extra k h j f d +
      extra k h j f (d+h) ≤ 4*combinedBill ((k:ℤ)+1) (remCount k h j f d) := by
  have hv : (h:ZMod (k+1)).val=h := val_cast _ (by omega)
  have he : (d+h).val%2=d.val%2 := by rw [parity_add hp,hv];omega
  unfold extra evenCost oddErrors
  rw [he,rem_opposite hp]
  by_cases hn : d.val%2=0
  · simp only [if_pos hn,combinedBill,Quartets.single,shared]
    omega
  have hm : step2 d≠0 := by
    intro hz
    rw [special_index hp hd hz,hv] at hn
    contradiction
  simp only [if_neg hn,combinedBill,Quartets.single,remCount,if_neg hm,pairCount]
  omega

lemma doubled (hp : k+1=2*h) (hw : binary w) (ha : anti w h) (f : ℕ → ℤ) (j : ℕ) :
    (∑ d ∈ initial w, shared ((k:ℤ)+1) (remCount k h j f (step2 d))) ≤
      ∑ d, evenCost k h j f d := by
  have he (d : ZMod (k+1)) : 0 ≤ evenCost k h j f d := by
    have := rem_ge f h j d
    unfold evenCost shared
    split <;> omega
  have hx := sum_le_sum_of_subset_of_nonneg (f:=evenCost k h j f) (subset_univ (doubles w))
    (fun d _ _ => he d)
  rw [doubles,sum_image (inj_initial hp hw ha)] at hx
  refine le_trans (le_of_eq (sum_congr rfl fun d hd => ?_)) hx
  rw [evenCost,if_pos (even_val hp (show step2 d ∈ doubles w from mem_image_of_mem _ hd))]

lemma account (hp : k+1=2*h) (hh : h%2=0) (hw : binary w) (ha : anti w h)
    (f : ℕ → ℤ) (j : ℕ) :
    (∑ d ∈ initial w, Quartets.single ((k:ℤ)+1) (remCount k h j f d)) +
    (∑ d ∈ initial w, shared ((k:ℤ)+1) (remCount k h j f (step2 d))) +
    64*(∑ d, oddErrors k h j f d) ≤
      4*∑ d ∈ initial w, combinedBill ((k:ℤ)+1) (remCount k h j f d) := by
  have he := sum_le_sum (pair hp hh f j (w:=w))
  rw [sum_add_distrib,sum_add_distrib,add_assoc,
    half_split hp (initial_sep hp hw ha) (count_initial hp hw ha),← mul_sum] at he
  simp only [extra,sum_add_distrib,← mul_sum] at he
  linarith only [he,doubled hp hw ha f j]

#print axioms account

end Erdos176.Sectors
