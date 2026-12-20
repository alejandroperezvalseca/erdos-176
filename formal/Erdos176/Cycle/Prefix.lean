import Erdos176.Cycle.Charge

/-! Only the first failed comparison needs a charge. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable {i j t : ℕ} {late : Bool} {w : ZMod (k+1) → ℤ}

lemma selected_read (hk : 5 ≤ k) (hi : active k i j) (hj : j<k) (ht : valid late t)
    (hz : charge k w f late t i j = 0)
    (hp : selected w late t ((i:ZMod (k+1))-j) (path k f i j (place k t late))) :
    path k f i j (place k t late) = w ((t:ZMod (k+1))*(i-j)) := by
  apply read_site hk hi hj ht
  have he : relevant k w f late t i j := ⟨hi,hp⟩
  rw [charge,if_pos he] at hz
  rwa [cost,if_pos hi]

lemma prefix_two (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hi : active k i j) (hj : j<k)
    (hs : ap k (path k f i j) 1 1 = f (i*(k+1))) (hb : firstCost k w f i j = 0) :
    allowed w ((i:ZMod (k+1))-j) ∧ w ((i:ZMod (k+1))-j)=f (i*(k+1)) ∧
      path k f i j 1 = path k f i j (k+1+1) ∧ path k f i j 2 = f (i*(k+1)) := by
  let d := (i:ZMod (k+1))-j
  have h1 := charge_nonneg w f false 1 i j
  have h2 := charge_nonneg w f true 1 i j
  have h3 := charge_nonneg w f false 2 i j
  unfold firstCost at hb
  have e1 : path k f i j 1 = w d := by
    simpa [place,d] using selected_read hk hi hj (late:=false) (t:=1)
      (by unfold valid;decide) (w:=w) (f:=f) (by omega) (by simp [selected])
  have e2 : path k f i j (k+1+1) = w d := by
    simpa [place,d] using selected_read hk hi hj (late:=true) (t:=1)
      (by unfold valid;decide) (w:=w) (f:=f) (by omega) (by simp [selected])
  have h := e1.trans e2.symm
  have hforce := forced_prefix safe hk hi.1 hj hi.2 hs 2 (by decide)
    (by intro t ht hu; rw [show t=1 by omega]; exact h)
  have he := e1.symm.trans (hforce 1 (by decide) (by decide))
  have he' := hforce 2 (by decide) (by decide)
  have hread : path k f i j 2 = w (step2 d) := by
    have hc : selected w false 2 d (path k f i j (place k 2 false)) := by
      simpa [selected,place] using he.trans he'.symm
    simpa [place,d,step2,two_mul] using selected_read hk hi hj (late:=false) (t:=2)
      (by unfold valid;decide) (w:=w) (f:=f) (by omega) hc
  exact ⟨he.trans (he'.symm.trans hread),he,h,he'⟩

lemma prefix_four (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hi : active k i j) (hj : j<k)
    (hs : ap k (path k f i j) 1 1 = f (i*(k+1)))
    (hb : firstCost k w f i j = 0) (hr : restCost k w f i j = 0) :
    passes w ((i:ZMod (k+1))-j) := by
  let d := (i:ZMod (k+1))-j
  obtain ⟨ha,he,h1,h2⟩ := prefix_two safe hk hi hj hs hb
  have ew : w (step2 d) = f (i*(k+1)) := ha.symm.trans he
  have h3 := charge_nonneg w f true 2 i j
  have h4 := charge_nonneg w f false 3 i j
  have h5 := charge_nonneg w f true 3 i j
  have h6 := charge_nonneg w f false 4 i j
  unfold restCost at hr
  have e2 : path k f i j (k+1+2) = w (step2 d) := by
    simpa [place,d,step2,two_mul] using selected_read hk hi hj (late:=true) (t:=2)
      (by unfold valid;decide) (w:=w) (f:=f) (by omega) (by simpa [selected] using ha)
  have e3 := selected_read hk hi hj (late:=false) (t:=3)
    (by unfold valid;decide) (w:=w) (f:=f) (by omega) (by simp [selected])
  have e4 := selected_read hk hi hj (late:=true) (t:=3)
    (by unfold valid;decide) (w:=w) (f:=f) (by omega) (by simp [selected])
  have hc (t : ℕ) (ht : 1 ≤ t) (hu : t<4) :
      path k f i j t = path k f i j (k+1+t) := by
    have : t=1 ∨ t=2 ∨ t=3 := by omega
    rcases this with rfl|rfl|rfl
    · exact h1
    · exact h2.trans (ew.symm.trans e2.symm)
    · exact e3.trans e4.symm
  have e5 := forced_prefix safe hk hi.1 hj hi.2 hs 4 (by decide) hc 4 (by decide) (by decide)
  have hp : selected w false 4 d (path k f i j (place k 4 false)) := by
    simp only [selected,show (4:ℕ)≠2 by decide,if_false,if_true]
    exact ⟨ha,ew.trans e5.symm⟩
  have e6 := selected_read hk hi hj (late:=false) (t:=4)
    (by unfold valid;decide) (w:=w) (f:=f) (by omega) hp
  refine ⟨ha,?_⟩
  change w (step2 d) = w (step2 (step2 d))
  rw [show step2 (step2 d)= ((4:ℕ):ZMod (k+1))*d by unfold step2; push_cast; ring]
  exact ew.trans (e5.symm.trans e6)


end Erdos176.Cycle
