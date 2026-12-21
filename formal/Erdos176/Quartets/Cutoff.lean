import Erdos176.Quartets.Conversion
import Erdos176.Interlace.Odd

/-! Seven finite comparisons cover the remaining even half-periods from 242. -/
namespace Erdos176.Quartets
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

lemma band : ∀ i ∈ range 7,
    Smooth.valid (243+4*i) 11 32 2800 (720*((243:ℤ)+4*i+1)) (lower (243+4*i)) := by
  decide +kernel

lemma even_half (safe : Safe (k^2) k f) (hk : 242 ≤ k) (hu : k < 268) (hp : k+1=2*h)
    (hh : h%2=0) : False := by
  have ht := band ((k-243)/4) (mem_range.mpr (by omega))
  rw [show 243+4*((k-243)/4)=k by omega,
    show (243:ℤ)+4*((k-243)/4:ℕ)+1=(k:ℤ)+1 by omega] at ht
  exact Smooth.apply_valid safe (by omega) ht (fun _ hj => even_price safe (by omega) hp hh hj)

theorem three (safe : Safe (k^2) k f) (hk : 242 ≤ k) (hm : k%4=3) : False := by
  by_cases hn : 268 ≤ k
  · exact Smooth.three safe hn hm
  exact even_half safe hk (by omega) (h:=(k+1)/2) (by omega) (by omega)

#print axioms three

end Erdos176.Quartets
