import Erdos176.Grid.Turn
import Erdos176.Cycle.Clean

/-! A window that starts in the second position also forces a run. -/
namespace Erdos176.Grid
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable {i j t : ℕ} {w : ZMod (k+1) → ℤ}

lemma advance (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hi : active k i j) (hj : j<k)
    (ht : 1 ≤ t) (hu : t≤3) (s : ℤ)
    (hw : ap k (Cycle.path k f i j) (1+t) 1=s)
    (he : Cycle.path k f i j (k+1+t)=s) :
    Cycle.path k f i j (1+t) = s ∧ ap k (Cycle.path k f i j) (1+t+1) 1=s := by
  let F := Cycle.path k f i j
  have ha : |ap k F (1+t+1) 1| ≤ 1 := by
    apply path_safe safe hi.2
    · exact pos_middle (by have := hi.1; unfold deep at this;omega) hj hi.2 (by omega) (by omega)
    · rw [show 1+t+1+(k-1)=k+1+t by omega]
      exact pos_forward hi.1 hj hu
  have hx : ap k F (1+t) 1=F (1+t+k) := by
    rw [show 1+t+k=k+1+t by omega]
    exact hw.trans he.symm
  have hh := next_one F (fun _ => safe.sign _) (1+t) hx ha
  exact ⟨hh.1.trans hw,hh.2.trans hw⟩

lemma read_one (hk : 5 ≤ k) (hi : active k i j) (hj : j<k)
    (hz : Cycle.cost k w f true 1 i j = 0) :
    Cycle.path k f i j (k+1+1)=w ((i:ZMod (k+1))-j) := by
  simpa [place] using read_site hk hi hj (by unfold valid;decide) hz

lemma read_two (hk : 5 ≤ k) (hi : active k i j) (hj : j<k)
    {l : Bool} (hz : Cycle.cost k w f l 2 i j = 0) :
    Cycle.path k f i j (place k 2 l)=w (step2 ((i:ZMod (k+1))-j)) := by
  simpa [step2,two_mul] using read_site hk hi hj (by unfold valid;omega) hz

lemma read_four (hk : 5 ≤ k) (hi : active k i j) (hj : j<k)
    (hz : Cycle.cost k w f false 4 i j = 0) :
    Cycle.path k f i j 4=w (step2 (step2 ((i:ZMod (k+1))-j))) := by
  have he (d : ZMod (k+1)) : step2 (step2 d) = ((4:ℕ):ZMod (k+1))*d := by
    unfold step2; push_cast; ring
  rw [he]
  exact read_site hk hi hj (by unfold valid;decide) hz


end Erdos176.Grid
