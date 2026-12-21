import Erdos176.Diagonal.Tilt
import Erdos176.Smooth.Settings

/-! The tilted diagonal cannot occur in the next fourteen admissible lengths. -/
namespace Erdos176.Diagonal
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

open Smooth
set_option maxRecDepth 8192

def price (k j : ℕ) :=
  ((k:ℤ)-4*j-3)*(3*((k:ℤ)+1)^2-20*(2*Trim.width j+3)*((k:ℤ)+1))

lemma band : ∀ i ∈ range 14,
    Smooth.valid (237+4*i) 11 33 2950 20 (price (237+4*i)) := by decide +kernel

theorem heavy (safe : Safe (k^2) k f) (hk : 236 ≤ k) (hu : k < 293) (hp : k+1=2*h)
    (hh : h%2=1) (hc : Nat.Coprime 3 (k+1)) (hl : tilted k f) : False := by
  have ht := band ((k-237)/4) (mem_range.mpr (by omega))
  rw [show 237+4*((k-237)/4)=k by omega] at ht
  exact apply_valid safe (by omega) ht
    (fun _ hj => tilted_rows safe (by omega) hp hh hc hl hj)

#print axioms heavy

end Erdos176.Diagonal
