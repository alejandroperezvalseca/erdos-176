import Erdos176.Cycle.Errors

/-! The first, second and fourth members of a clean run give a cyclic hit. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

variable {i j t : ℕ} {late : Bool} {w : ZMod (k+1) → ℤ}

lemma read_site (hk : 5 ≤ k) (hi : active k i j) (hj : j<k) (ht : valid late t)
    (hz : cost k w f late t i j = 0) :
    path k f i j (place k t late) = w ((t:ZMod (k+1))*(i-j)) := by
  have hh := (site_range hk hi hj ht).1
  have h0 : (k : ZMod (k+1))+1=0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using ZMod.natCast_self (k+1)
  have he : ((pos k i j (place k t late)).toNat : ZMod (k+1)) =
      (t:ZMod (k+1))*(i-j) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hh]
    unfold pos place
    cases late <;> simp only [Bool.false_eq_true,if_false,if_true] <;> push_cast <;>
      rw [h0] <;> ring
  unfold cost at hz
  rw [if_pos hi,discrepancy,he] at hz
  unfold gap at hz
  split at hz
  · assumption
  · omega

lemma clean_run (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hi : active k i j) (hj : j<k)
    (hs : ap k (path k f i j) 1 1 = f (i*(k+1))) (hb : bad k w f i j = 0) :
    passes w ((i:ZMod (k+1))-j) ∧ w ((i:ZMod (k+1))-j)=f (i*(k+1)) := by
  have hh (late : Bool) (t : ℕ) (ht : valid late t) :
      path k f i j (place k t late) = w ((t:ZMod (k+1))*(i-j)) := by
    apply read_site hk hi hj ht
    have h1 := cost_nonneg w f false 1 i j
    have h2 := cost_nonneg w f false 2 i j
    have h3 := cost_nonneg w f false 3 i j
    have h4 := cost_nonneg w f false 4 i j
    have h5 := cost_nonneg w f true 1 i j
    have h6 := cost_nonneg w f true 2 i j
    have h7 := cost_nonneg w f true 3 i j
    unfold bad at hb
    rcases ht with ⟨hl,hu,hx⟩
    cases late
    · have he : t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
      rcases he with rfl|rfl|rfl|rfl <;> omega
    · have he : t=1 ∨ t=2 ∨ t=3 := by have := hx rfl; omega
      rcases he with rfl|rfl|rfl <;> omega
  have hc (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 3) :
      path k f i j t = path k f i j (k+1+t) :=
    (hh false t ⟨ht,by omega,by intro h; cases h⟩).trans
      (hh true t ⟨ht,by omega,fun _ => ht'⟩).symm
  have hu := forced_run safe hk hi.1 hj hi.2 hs hc
  have eq (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 4) :
      w ((t:ZMod (k+1))*(i-j)) = f (i*(k+1)) :=
    (hh false t ⟨ht,ht',by intro h;cases h⟩).symm.trans (hu t ht ht')
  let d := (i:ZMod (k+1))-j
  have he1 : w d = f (i*(k+1)) := by simpa [d] using eq 1 (by decide) (by decide)
  have he2 : w (step2 d) = f (i*(k+1)) := by
    rw [show step2 d= ((2:ℕ):ZMod (k+1))*d by unfold step2; push_cast; ring]
    exact eq 2 (by decide) (by decide)
  have he4 : w (step2 (step2 d)) = f (i*(k+1)) := by
    rw [show step2 (step2 d)= ((4:ℕ):ZMod (k+1))*d by unfold step2; push_cast; ring]
    exact eq 4 (by decide) (by decide)
  exact ⟨⟨he1.trans he2.symm,he2.trans he4.symm⟩,he1⟩

end Erdos176.Cycle
