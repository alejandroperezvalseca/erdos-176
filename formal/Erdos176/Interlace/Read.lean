import Erdos176.Interlace.Window

/-! Read the grid test at either origin, using only the required successive windows. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

lemma forward (safe : Safe (k^2) k f) (hf : Fits k a L) (hk : 5 ≤ k)
    (hi : active k i v) (hv : v<L) (_ht : 1 ≤ t) (hu : t≤3) (he : i+t<L)
    (s : ℤ)
    (hw : ap k (Cycle.path k (move a f) i v) (1+t) 1=s)
    (hz : Cycle.path k (move a f) i v (k+1+t)=s) :
    Cycle.path k (move a f) i v (1+t) = s ∧ ap k (Cycle.path k (move a f) i v) (1+t+1) 1=s := by
  let F := Cycle.path k (move a f) i v
  have ha : |ap k F (1+t+1) 1| ≤ 1 := by
    apply shifted_ap safe hi.2
    · exact middle_position hf (by omega) hv (by omega)
    rw [show 1+t+1+(k-1)=k+1+t by omega]
    exact last_position hf (by have := hi.1;unfold deep at this;omega) he hv
  have hx : ap k F (1+t) 1=F (1+t+k) := by
    rw [show 1+t+k=k+1+t by omega]
    exact hw.trans hz.symm
  have hh := next_one F (fun _ => safe.sign _) (1+t) hx ha
  exact ⟨hh.1.trans hw,hh.2.trans hw⟩

def firstCostAt (k : ℕ) (w : ZMod (k+1) → ℤ) (g : ℕ → ℤ) (d : ZMod (k+1)) (i v : ℕ) :=
  role k w g {d} 1 (fun _ => true) i v + role k w g {d} 2 (fun _ => false) i v

lemma first_cost_ge (w : ZMod (k+1) → ℤ) (g : ℕ → ℤ) (d : ZMod (k+1)) (i v : ℕ) :
    0 ≤ firstCostAt k w g d i v := add_nonneg (role_nonneg ..) (role_nonneg ..)

lemma first_hit (safe : Safe (k^2) k f) (hf : Fits k a L) (hk : 5 ≤ k)
    (hi : active k i v) (hv : v<L) (hu : i+1<L)
    (hs : ap k (Cycle.path k (move a f) i v) 2 1 = w (Grid.diff k i v))
    (hd : d ∈ initial w) (he : Grid.diff k i v=d) :
    1 ≤ firstCostAt k w (move a f) d i v := by
  by_contra hb
  have h := hf.small
  have hv' : v<k := by omega
  have ne := (mem_filter.mp hd).2
  simp only [firstCostAt,role,mem_singleton,if_pos he] at hb
  have h1 := Cycle.cost_nonneg w (move a f) true 1 i v
  have h2 := Cycle.cost_nonneg w (move a f) false 2 i v
  have e1 := read_one hk hi hv' (w:=w) (f:=move a f) (by omega)
  have e2 := read_two hk hi hv' (l:=false) (w:=w) (f:=move a f) (by omega)
  have hx := forward safe hf hk hi hv (t:=1) (by decide) (by decide) hu _ hs e1
  subst d
  exact ne (hx.1.symm.trans e2)

lemma late_hit (safe : Safe (k^2) k f) (hf : Fits k a L) (hk : 5 ≤ k)
    (hi : active k i v) (hv : v<L) (hu : i+3<L)
    (hs : ap k (Cycle.path k (move a f) i v) 2 1 = w (Grid.diff k i v))
    (hd : Grid.diff k i v ∈ later w) :
    1 ≤ lateCost k w (move a f) i v := by
  by_contra hb
  have h := hf.small
  have hv' : v<k := by omega
  simp only [lateCost,role,if_pos hd] at hb
  have h1 := Cycle.cost_nonneg w (move a f) true 1 i v
  have h2 := Cycle.cost_nonneg w (move a f) true 2 i v
  have h3 := Cycle.cost_nonneg w (move a f) (atThree w (Grid.diff k i v)) 3 i v
  have h4 := Cycle.cost_nonneg w (move a f) false 4 i v
  have e1 := read_one hk hi hv' (w:=w) (f:=move a f) (by omega)
  have e2 := read_two hk hi hv' (l:=true) (w:=w) (f:=move a f) (by omega)
  have e4 := read_four hk hi hv' (w:=w) (f:=move a f) (by omega)
  have ha := (mem_filter.mp hd).2.1
  have hn := (mem_filter.mp hd).2.2
  have f1 := forward safe hf hk hi hv (t:=1) (by decide) (by decide) (by omega) _ hs e1
  have f2 := forward safe hf hk hi hv (t:=2) (by decide) (by decide) (by omega) _ f1.2 (e2.trans ha.symm)
  have e3 := third_entry hk hi hv' f2.1 (by omega)
  have f3 := forward safe hf hk hi hv (t:=3) (by decide) (by decide) hu _ f2.2 e3
  exact hn (ha.symm.trans (f3.1.symm.trans e4))

lemma both_hits (safe : Safe (k^2) k f) (hf : Fits k a L) (hk : 5 ≤ k)
    (hi : active k i v) (hv : v<L) (hu : i+3<L)
    (hs : ap k (Cycle.path k (move a f) i v) 2 1 = w (Grid.diff k i v))
    (hd : d ∈ oddFail w) (he : Grid.diff k i v=d) :
    1 ≤ sharedCost k w (move a f) {d} i v := by
  subst d
  have hn := (mem_filter.mp hd).2.2
  by_cases hh : allowed w (Grid.diff k i v)
  · have hl : Grid.diff k i v ∈ later w :=
      mem_filter.mpr ⟨mem_univ _,hh,fun h => hn ⟨hh,h⟩⟩
    have hc := late_hit safe hf hk hi hv hu hs hl
    simpa only [sharedCost,lateCost,role,mem_singleton,if_pos rfl,if_pos hl,atTwo,decide_eq_true hh] using hc
  · have hl : Grid.diff k i v ∈ initial w := mem_filter.mpr ⟨mem_univ _,hh⟩
    have hc := first_hit safe hf hk hi hv (by omega) hs hl rfl
    have h3 := Cycle.cost_nonneg w (move a f) (atThree w (Grid.diff k i v)) 3 i v
    have h4 := Cycle.cost_nonneg w (move a f) false 4 i v
    simp only [sharedCost,firstCostAt,role,mem_singleton,if_true,atTwo,decide_eq_false hh] at hc ⊢
    linarith only [hc,h3,h4]

end Erdos176.Interlace
