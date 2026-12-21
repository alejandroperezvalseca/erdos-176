import Erdos176.Coupling.Test
import Erdos176.Distinguished.Light

/-! Allow an arbitrary nonnegative list of weights on the positive slots. -/
namespace Erdos176.Bias
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000
open Truncation
open Distinguished

open Smooth Coupling
variable {M C : ℕ} {u z a' den H J : ℤ} {b : ℕ → ℤ}

def weight (v : List ℕ) (i : ℕ) : ℤ := if i=0 then 0 else (v[i-1]?.getD 0:ℕ)

def probes (k M C : ℕ) (v : List ℕ) : Choice :=
  {Restore.setting k M 0 C with
   v := weight v
   cost := Restore.rounded k M (weight v)}

theorem apply_probes {v : List ℕ} (safe : Safe (k^2) k f) (hk : 3≤k) (ho : k%2=1)
    (ok : Coupling.Pass (probes k M C v) k u z a' den b)
    (hh : bracket k (ends k f) (ends k f) ≤ 2*((k:ℤ)-1)*((k:ℤ)+2)*variance k 0 f-H)
    (hj : bracket k (beyond k f) (beyond k f) ≤ 4*((k:ℤ)-2)*((k:ℤ)-1)*variance k 0 f-J)
    (hr : u+z*variance k 0 f ≤ change k f H J)
    (hw : ∀ j, 4*(2*j+2) ≤ k+1 → b j ≤ den*variance k j f) : False := by
  obtain ⟨hm,hM,hl,hb,hc,hd,hi,he⟩ := ok
  have hv (i : ℕ) : 0 ≤ weight v i := by unfold weight;split <;>simp
  change 8*M ≤ k+1 at hM
  apply Coupling.exclude safe.sign hk hm he
  · intro j h
    change j < M at h
    exact hw j (by omega)
  refine coupled _ safe hk ho hm (by change 2*M ≤ k;omega) hl
    (fun i => Nat.cast_nonneg _) coeffU_sum hv (by simp [probes,weight])
    hb hc hd ?_ (Restore.bound safe (by omega) (by omega : 4*M ≤ k+1) hv)
    hi hh hj hr
  intro j hj' _
  change j < M at hj'
  exact Restore.test_floor safe (by omega) (by omega) (Restore.restored_ok hk (by omega))

abbrev usable (k M C : ℕ) (v : List ℕ) (den : ℤ) (b : ℕ → ℤ) :=
  Coupling.Pass (probes k M C v) k (intercept k) (Coupling.rate k) ((k:ℤ)-3) den b

lemma use_weights {v : List ℕ} (safe : Safe (k^2) k f) (hk : 11≤k) (ho : k%2=1)
    (ok : usable k M C v den b)
    (hw : ∀ j, 4*(2*j+2) ≤ k+1 → b j ≤ den*variance k j f) : False := by
  exact apply_probes (H:=0) (J:=0) safe (by omega) ho ok
    (by simpa only [sub_zero] using ends_square safe (by omega))
    (by simpa only [sub_zero] using beyond_sq safe.sign (by omega))
    (by simpa using change_lower safe hk 0 0) hw

#print axioms use_weights

end Erdos176.Bias
