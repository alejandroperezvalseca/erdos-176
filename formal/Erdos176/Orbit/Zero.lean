import Erdos176.Quartets.Conversion
import Erdos176.Distinguished.Light

/-! Delete the opposite pair containing zero before counting the four cyclic shifts. -/
namespace Erdos176.Orbit
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000
open Quartets Distinguished
variable {u : ZMod (k+1)}

def remCount (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  if step2 d=0 then (0:ℤ) else pairCount k h j f d

lemma rem_ge (f : ℕ → ℤ) (h j : ℕ) (d : ZMod (k+1)) : 0 ≤ remCount k h j f d := by
  unfold remCount
  split
  · exact le_rfl
  · exact pairCount_ge ..

lemma rem_opposite (hp : k+1=2*h) (f : ℕ → ℤ) (j : ℕ) (d : ZMod (k+1)) :
    remCount k h j f (d+h)=remCount k h j f d := by
  have he : step2 (d+(h:ZMod (k+1))) = step2 d := by
    unfold step2
    rw [add_add_add_comm,double_h h hp,add_zero]
  rw [remCount,he,opposite_count hp,remCount]

lemma zero_sum (hp : k+1=2*h) (hu : u+u=(h:ZMod (k+1))) (hg : binary G)
    (hd : d=(h:ZMod (k+1)) ∨ d+u=(h:ZMod (k+1))) :
    Quartets.around (delta G) u h d ≤ 2*((k:ℤ)+1) := by
  have he : delta G 0=0 := by simp [delta,gap]
  have hx := (compare_delta hg u (h:ZMod (k+1))).2.2.2
  rw [Nat.cast_add,Nat.cast_one] at hx
  unfold Quartets.around
  rcases hd with h1|h1
  · rw [h1,double_h h hp,he,show (h:ZMod (k+1))+u+h=u by
      rw [add_comm _ u,add_assoc,double_h h hp,add_zero],add_comm _ u]
    linarith
  · have hh := add_right_cancel (h1.trans hu.symm)
    rw [hh,hu,double_h h hp,he]
    linarith

lemma special_index (hp : k+1=2*h) (hd : d ∈ initial w) (hz : step2 d=0) :
    d=(h:ZMod (k+1)) := by
  rcases two_preimages hp d 0 (by rw [hz,step2,zero_add]) with h0|h1
  · have he := (mem_filter.mp hd).2
    exact (he (by simp [allowed,h0,step2])).elim
  · simpa only [zero_add] using h1

lemma double_case (hp : k+1=2*h) (hu : u+u=(h:ZMod (k+1)))
    (hd : d ∈ initial w) (he : d+u ∈ initial w) (hn : d≠(h:ZMod (k+1)))
    (hm : d+u≠(h:ZMod (k+1))) :
    step2 d≠0 ∧ step2 (d+u)≠0 ∧ step2 (step2 d)≠0 ∧ step2 (step2 (d+u))≠0 := by
  have h1 : step2 d≠0 := fun h => hn (special_index hp hd h)
  have h2 : step2 (d+u)≠0 := fun h => hm (special_index hp he h)
  have hx : step2 (d+u) = step2 d+h := by unfold step2;rw [add_add_add_comm,hu]
  have h3 : step2 (step2 d)≠0 := by
    intro hz
    rcases two_preimages hp (step2 d) 0 (by rw [hz,step2,zero_add]) with h0|h1'
    · exact h1 h0
    exact h2 (by rw [hx,h1',zero_add,double_h h hp])
  refine ⟨h1,h2,h3,?_⟩
  rw [hx,step2,add_add_add_comm,double_h h hp,add_zero]
  exact h3

end Erdos176.Orbit
