import Erdos176.Interlace.Light
import Erdos176.Interlace.Tilt
import Erdos176.Diagonal.Band
import Erdos176.Smooth.Cutoff

/-! Project both diagonals in the case of odd half-period. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

open Smooth
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

def secondPrice (k j : ℕ) :=
  ((k:ℤ)-4*j-3)*(3*((k:ℤ)+1)^2-20*(2*(buffer j:ℤ)+4)*((k:ℤ)+1))

def jointPrice (k j : ℕ) :=
  gamma ((k:ℤ)+1) (2*j+2) * (((k:ℤ)+1)^2-9-9*(2*(buffer j:ℤ)+3)*((k:ℤ)+1))

lemma second_band : ∀ i ∈ range 11,
    Smooth.valid (249+4*i) 11 33 2950 20 (secondPrice (249+4*i)) := by decide +kernel

lemma joint_band : ∀ i ∈ range 11,
    Smooth.valid (249+4*i) 11 33 2950 (18*((249:ℤ)+4*i+1)) (jointPrice (249+4*i)) := by
  decide +kernel

lemma odd_half (safe : Safe (k^2) k f) (hk : 249 ≤ k) (hu : k < 293) (hp : k+1=2*h)
    (hh : h%2=1) (hc : Nat.Coprime 3 (k+1)) : False := by
  rcases le_total ((k:ℤ)+1) (2*imbalance (maincol k f)) with h0|h0
  · exact Diagonal.heavy safe (by omega) hu hp hh hc h0
  rcases le_total ((k:ℤ)+1) (2*imbalance (second k h f)) with h1|h1
  · have ht := second_band ((k-249)/4) (mem_range.mpr (by omega))
    rw [show 249+4*((k-249)/4)=k by omega] at ht
    exact apply_valid safe (by omega) ht
      (fun _ hj => moved_rows safe (by omega) hp hh hc h1 hj)
  have ht := joint_band ((k-249)/4) (mem_range.mpr (by omega))
  rw [show 249+4*((k-249)/4)=k by omega,
    show (249:ℤ)+4*((k-249)/4:ℕ)+1=(k:ℤ)+1 by omega] at ht
  exact apply_valid safe (by omega) ht (fun _ hj => light_price safe (by omega) hp hh hj h0 h1)

theorem one (safe : Safe (k^2) k f) (hk : 242 ≤ k) (hm : k%4=1) : False := by
  by_cases hn : 278 ≤ k
  · exact Smooth.one safe hn hm
  by_cases hd : 3 ∣ k+1
  · exact Mirror.divisor3 safe (by omega) hd
  exact odd_half safe (by omega) (by omega) (h:=(k+1)/2) (by omega) (by omega)
    (Nat.prime_three.coprime_iff_not_dvd.mpr hd)

#print axioms one

end Erdos176.Interlace
