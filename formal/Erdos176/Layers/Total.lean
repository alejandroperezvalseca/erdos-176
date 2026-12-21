import Erdos176.Layers.Pairs

/-! Sum the minimum over ordinary pairs and add the two exceptional columns. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Grid Cap Interior Trim Interlace Distinguished
variable {d : ZMod (k+1)} {g : Choice} {w floors : ℕ → ℤ}

def paid (u : Row) (k h j : ℕ) (f : ℕ → ℤ) :=
  ∑ d ∈ (group k h f).erase (h:ZMod (k+1)), u.due (pairCount k h j f d)

def rowSum (u : Row) (k j : ℕ) (f : ℕ → ℤ) :=
  ∑ b ∈ range (k+1), u.score |column k j f b|

lemma read_sum (hp : k+1=2*h) (u : Row) (j : ℕ) (f : ℕ → ℤ) :
    ∑ d ∈ group k h f, readPair u k h j f d = rowSum u k j f := by
  let G (d : ZMod (k+1)) := u.score |column k j f d.val|
  have hw := model_binary k h f
  have ha := model_anti hp f
  have he := half_split hp (initial_sep hp hw ha) (count_initial hp hw ha) G
  rw [← sum_range_cycle,← sum_add_distrib] at he
  refine he.trans (sum_congr rfl fun d hd => ?_)
  unfold G
  rw [val_cast d (mem_range.mp hd)]

lemma all_strips (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hg : 8*g.M ≤ k+1) (ht : 0 ≤ floorPath (chain (row g k w) 0 g.M) (k+1))
    (d : ZMod (k+1)) :
    0 ≤ ∑ j ∈ range g.M, (readPair (row g k w j) k h j f d -
      w j*(row g k w j).due (pairCount k h j f d)) := by
  refine path_nonneg (row g k w) (count k h f d) _ ?_ ?_ ?_ ht
  · intro j hj
    exact pair_le safe hk hp (by omega) g w d
  · intro j hj
    exact two_delete safe.sign h (by omega) d
  have hh := (skew_bounds safe hk hp (by omega : 2*0 < k) d).1
  unfold count
  omega

lemma ordinary (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hg : 8*g.M ≤ k+1) (ht : 0 ≤ floorPath (chain (row g k w) 0 g.M) (k+1)) :
    (∑ j ∈ range g.M, w j*paid (row g k w j) k h j f) ≤
    ∑ j ∈ range g.M, ∑ d ∈ (group k h f).erase (h:ZMod (k+1)), readPair (row g k w j) k h j f d := by
  let T := (group k h f).erase (h:ZMod (k+1))
  have he := sum_nonneg (s:=T) fun d _ => all_strips safe hk hp hg ht d
  rw [sum_comm] at he
  simp only [sum_sub_distrib,← mul_sum,sub_nonneg] at he
  exact he

lemma row_lower (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (ok : Ready g k w)
    (hf : ∀ j<g.M, floors j ≤ paid (row g k w j) k h j f) :
    account g k w floors ≤ ∑ j ∈ range g.M, rowSum (row g k w j) k j f := by
  obtain ⟨_,hg,_,_,_,_,_,_,hw,ht⟩ := ok
  have hd : (h:ZMod (k+1)) ∈ group k h f :=
    distinguished hp (model_binary k h f) (model_anti hp f)
  have he := ordinary safe hk hp hg ht
  have hc := sum_le_sum (s:=range g.M) fun j hj =>
    mul_le_mul_of_nonneg_left (hf j (mem_range.mp hj)) (hw j hj).2
  rw [account,sum_add_distrib]
  refine le_trans (add_le_add (le_refl _) (hc.trans he)) ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have := mem_range.mp hj
  rw [← read_sum hp,add_comm,← sum_erase_add _ _ hd]
  exact add_le_add (le_refl _) (exceptional safe hp (by omega) g w)

#print axioms row_lower

end Erdos176.Layers
