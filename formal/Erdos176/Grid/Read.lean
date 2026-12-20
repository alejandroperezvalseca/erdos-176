import Erdos176.Grid.Advance
import Erdos176.Grid.Tally

/-! If a prescribed crossing fails a cyclic test, at least one of the selected positions is wrong. -/
namespace Erdos176.Grid
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable {i j : ℕ} {w : ZMod (k+1) → ℤ}

lemma fails_early (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hi : active k i j) (hj : j<k)
    (hs : ap k (Cycle.path k f i j) 2 1 = w (diff k i j)) (hd : diff k i j ∈ initial w) :
    1 ≤ shortCost k w f i j := by
  by_contra hb
  simp only [shortCost,role,if_pos hd] at hb
  have h1 := Cycle.cost_nonneg w f true 1 i j
  have h2 := Cycle.cost_nonneg w f false 2 i j
  have e1 := read_one hk hi hj (w:=w) (f:=f) (by omega)
  have e2 := read_two hk hi hj (l:=false) (w:=w) (f:=f) (by omega)
  have h := advance safe hk hi hj (t:=1) (by decide) (by decide) _ hs e1
  exact (mem_filter.mp hd).2 (h.1.symm.trans e2)

lemma third_entry (hk : 5 ≤ k) (hi : active k i j) (hj : j<k)
    (hs : Cycle.path k f i j 3 = w (diff k i j))
    (hz : Cycle.cost k w f (atThree w (diff k i j)) 3 i j = 0) :
    Cycle.path k f i j (k+1+3) = w (diff k i j) := by
  have he := read_site hk hi hj (by unfold valid;omega) hz
  change Cycle.path k f i j (place k 3 (atThree w (diff k i j))) =
    w (mult (k+1) 3 (diff k i j)) at he
  unfold atThree at he
  by_cases hh : w (mult (k+1) 3 (diff k i j))=w (diff k i j)
  · rw [decide_eq_true hh] at he
    exact he.trans hh
  · rw [decide_eq_false hh] at he
    exact (hh (he.symm.trans hs)).elim

lemma fails_late (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hi : active k i j) (hj : j<k)
    (hs : ap k (Cycle.path k f i j) 2 1 = w (diff k i j)) (hd : diff k i j ∈ later w) :
    1 ≤ lateCost k w f i j := by
  by_contra hb
  simp only [lateCost,role,if_pos hd] at hb
  have h1 := Cycle.cost_nonneg w f true 1 i j
  have h2 := Cycle.cost_nonneg w f true 2 i j
  have h3 := Cycle.cost_nonneg w f (atThree w (diff k i j)) 3 i j
  have h4 := Cycle.cost_nonneg w f false 4 i j
  have e1 := read_one hk hi hj (w:=w) (f:=f) (by omega)
  have e2 := read_two hk hi hj (l:=true) (w:=w) (f:=f) (by omega)
  have e4 := read_four hk hi hj (w:=w) (f:=f) (by omega)
  have ha := (mem_filter.mp hd).2.1
  have hn := (mem_filter.mp hd).2.2
  have f1 := advance safe hk hi hj (t:=1) (by decide) (by decide) _ hs e1
  have f2 := advance safe hk hi hj (t:=2) (by decide) (by decide) _ f1.2 (e2.trans ha.symm)
  have e3 := third_entry hk hi hj f2.1 (by omega)
  have f3 := advance safe hk hi hj (t:=3) (by decide) (by decide) _ f2.2 e3
  exact hn (ha.symm.trans (f3.1.symm.trans e4))


end Erdos176.Grid
