import Erdos176.Sectors.Floor
import Erdos176.Charges.Settings
import Erdos176.Stability.Bound

/-! Period 152 splits as 19 times 8. -/
namespace Erdos176.Sectors
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {D a : ℕ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

open Charges
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def vector151 : List ℕ := [375,340,303,265,227,174,139,103,69,21]
def tuning : Choice := { setting with v := Bias.weight vector151 }
def weights (k : ℕ) := select k [65828,513312,364592,207819,187028] (fun _ => 1)

theorem gap151 :
    bound tuning 151 (tariff 151 8) (weights 151) - limit tuning 151 =
      7912240830145413885242244568986318 := by decide +kernel

theorem pass151 : Pass tuning 151 (tariff 151 8) (weights 151) := by
  decide +kernel

lemma impossible (safe : Safe (k^2) k f) (hk : 88 ≤ k) (hp : k+1=2*h) (hh : h%2=0)
    (hr : r%2=1) (hd : r*D=k+1) (he : D%2=0)
    (ok : Pass tuning k (tariff k D) (weights k)) : False := by
  refine exclude safe (by omega) hp ok (fun _ => Nat.cast_nonneg _) total_u ?_ rfl
    (covers (M:=11) safe (by omega) hp hh (by omega) hr hd he)
  intro j
  change 0 ≤ Bias.weight vector151 j
  unfold Bias.weight
  split <;> simp

theorem square151 : ForcesTwo (151^2) 151 :=
  Stability.from_impossible fun _ h =>
    impossible h (by decide) (h:=76) (by decide) (by decide) (r:=19) (by decide)
      (by decide) (by decide) pass151

#print axioms gap151
#print axioms square151

end Erdos176.Sectors
