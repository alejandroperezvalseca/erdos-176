import Erdos176.Distinguished.Heavy
import Erdos176.Coupling.Cutoff

/-! Remove the final matrix at 201 using two comparisons in the kernel. -/
namespace Erdos176.Distinguished
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000
open Truncation

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

lemma heavy193 : Coupling.valid 193 11 32 2900 20 (tiltedPrice 193) := by decide +kernel
lemma heavy201 : Coupling.valid 201 11 33 3000 20 (tiltedPrice 201) := by decide +kernel
lemma light201 : Coupling.valid 201 9 36 2900 (27*((201:ℤ)+1)) (bothLight 201) := by
  decide +kernel

lemma light_case {M t C : ℕ} (safe : Safe (k^2) k f) (hk : 163 ≤ k)
    (hp : k+1=2*h) (hh : h%2=1) (hc : Nat.Coprime 3 (k+1))
    (ok : Coupling.valid k M t C 20 (tiltedPrice k)) :
    2*imbalance (maincol k f) ≤ (k:ℤ)+1 ∧ 2*imbalance (second k h f) ≤ (k:ℤ)+1 := by
  constructor
  · by_contra! h0
    exact Coupling.apply_valid safe (by omega) (by omega) ok (fun _ hj =>
      first safe hk hp hh hc h0.le hj)
  by_contra! h1
  exact Coupling.apply_valid safe (by omega) (by omega) ok (fun _ hj =>
    moved safe hk hp hh hc h1.le hj)

theorem at201 (safe : Safe (201^2) 201 f) : False := by
  have hp : 201+1=2*101 := by decide
  have hh : 101%2=1 := by decide
  obtain ⟨h0,h1⟩ := light_case safe (by decide) hp hh (by decide) heavy201
  exact Coupling.apply_valid safe (by decide) (by decide) light201
    (fun _ hj => light safe (by decide) hp hh hj h0 h1)

theorem one (safe : Safe (k^2) k f) (hk : 194 ≤ k) (hm : k%4=1) : False := by
  by_cases hn : 202 ≤ k
  · exact Coupling.one safe hn hm
  obtain rfl|rfl : k=197 ∨ k=201 := by omega
  · exact Mirror.divisor3 safe (by decide) (by decide)
  · exact at201 safe

theorem three (safe : Safe (k^2) k f) (hk : 194 ≤ k) (hm : k%4=3) : False := by
  by_cases hn : 202 ≤ k
  · exact Coupling.three safe hn hm
  obtain rfl|rfl : k=195 ∨ k=199 := by omega
  · exact Restore.divisor7 safe (by decide) (by decide)
  · exact Restore.divisor5 safe (by decide) (by decide)

#print axioms one
#print axioms three

end Erdos176.Distinguished
