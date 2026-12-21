import Erdos176.Restore.Band
import Erdos176.Truncation.Price

/-! The remaining length 225 is covered by two truncations and the heavy diagonal cases. -/
namespace Erdos176.Truncation
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

open Restore
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def joint (k j : ℕ) :=
  rate ((k:ℤ)+1) (2*j+2) * (((k:ℤ)+1)^2-8-9*(2*(buffer j:ℤ)+3)*((k:ℤ)+1))

lemma main_test : Restore.valid 225 11 34 2800 20 (Diagonal.price 225) := by decide +kernel

lemma moved_test : Restore.valid 225 11 34 2800 20 (secondPrice 225) := by decide +kernel

lemma joint_test : Restore.valid 225 10 36 2750 (27*((225:ℤ)+1)) (joint 225) := by decide +kernel

lemma at225 (safe : Safe (225^2) 225 f) : False := by
  have hp : 225+1=2*113 := by decide
  have hh : 113%2=1 := by decide
  have hc : Nat.Coprime 3 (225+1) := by decide
  rcases le_total ((225:ℤ)+1) (2*imbalance (maincol 225 f)) with h0|h0
  · exact Restore.apply_valid safe (by decide) main_test
      (fun _ hj => Diagonal.tilted_rows safe (by decide) hp hh hc h0 hj)
  rcases le_total ((225:ℤ)+1) (2*imbalance (second 225 113 f)) with h1|h1
  · exact Restore.apply_valid safe (by decide) moved_test
      (fun _ hj => moved_rows safe (by decide) hp hh hc h1 hj)
  exact Restore.apply_valid safe (by decide) joint_test
    (fun _ hj => lower safe (by decide) hp hh hj h0 h1)

theorem one (safe : Safe (k^2) k f) (hk : 218 ≤ k) (hm : k%4=1) : False := by
  by_cases hb : 226 ≤ k
  · exact Restore.one safe hb hm
  have he : k=221 ∨ k=225 := by omega
  rcases he with rfl|rfl
  · exact Mirror.divisor3 safe (by decide) (by decide)
  · exact at225 safe

theorem three (safe : Safe (k^2) k f) (hk : 218 ≤ k) (hm : k%4=3) : False := by
  by_cases hb : 226 ≤ k
  · exact Restore.three safe hb hm
  have he : k=219 ∨ k=223 := by omega
  rcases he with rfl|rfl
  · exact Restore.divisor5 safe (by decide) (by decide)
  · exact Restore.divisor7 safe (by decide) (by decide)

#print axioms one
#print axioms three

end Erdos176.Truncation
