import Erdos176.Diagonal.Sites

/-! Charge the failing shifts one residue at a time inside a strip. -/
namespace Erdos176.Diagonal
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

lemma shared_nonneg (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (S : Finset (ZMod (k+1))) (i v : ℕ) :
    0 ≤ sharedCost k w f S i v := by
  unfold sharedCost
  repeat' first | apply add_nonneg | apply role_nonneg

lemma hits (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hd : d ∈ oddFail w)
    (hi : active k i v) (hv : v<k) (hx : ap k (Cycle.path k f i v) 2 1 = w (Grid.diff k i v))
    (he : Grid.diff k i v ∈ ({d} : Finset (ZMod (k+1)))) :
    1 ≤ sharedCost k w f {d} i v := by
  have hf := (mem_filter.mp (show Grid.diff k i v ∈ oddFail w from (mem_singleton.mp he).symm ▸ hd)).2.2
  by_cases hh : allowed w (Grid.diff k i v)
  · have hl : Grid.diff k i v ∈ later w :=
      mem_filter.mpr ⟨mem_univ _,hh,fun h => hf ⟨hh,h⟩⟩
    have hu := fails_late safe hk hi hv hx hl
    simpa only [sharedCost,lateCost,role,if_pos he,if_pos hl,atTwo,decide_eq_true hh] using hu
  · have hl : Grid.diff k i v ∈ initial w := mem_filter.mpr ⟨mem_univ _,hh⟩
    have hu := fails_early safe hk hi hv hx hl
    have h3 := Cycle.cost_nonneg w f (atThree w (Grid.diff k i v)) 3 i v
    have h4 := Cycle.cost_nonneg w f false 4 i v
    simp only [sharedCost,shortCost,role,if_pos he,if_pos hl,atTwo,decide_eq_false hh] at hu ⊢
    linarith only [hu,h3,h4]

lemma pay_shared (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hd : d ∈ oddFail w)
    (hi : i<k) (hv : v<k) (j : ℕ) :
    4*failed w (maincol k f) {d} i v ≤
      4*sharedCost k w (mask k j w f) {d} i v+toll k f d i v+4*edges k j w f d i v := by
  have h0 := shared_nonneg w (mask k j w f) {d} i v
  have h1 := toll_nonneg safe (by omega) d hi hv
  have h2 := edges_nonneg k j w f d i v
  by_cases he : Grid.diff k i v=d
  case neg =>
    have h' : (i:ZMod (k+1))-v ≠ d := he
    rw [failed,if_neg (by simp [h'])]
    linarith only [h0,h1,h2]
  by_cases h : fringe k j i=0 ∧ fringe k j v=0
  · rw [shared_sites _ _ _ hk h.1 h.2,toll,if_pos he]
    have hm := middle h.1
    have hm' : margin k i=0 := by unfold margin;split_ifs <;> omega
    have he' := failure_estimate (w:=w) safe hk hi hv _ (shared_nonneg w f {d} i v)
      {d} (fun ha hs => hits safe hk hd ha hv hs)
    linarith only [he',hm',h2]
  have hx := pay_edge w f d (i:=i) (v:=v) (j:=j) (by
    have := fringe_nonneg k j i
    have := fringe_nonneg k j v
    omega)
  linarith only [hx,h0,h1]

end Erdos176.Diagonal
