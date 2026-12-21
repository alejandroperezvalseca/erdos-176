import Erdos176.Charges.Cubic
import Erdos176.Charges.Light

/-! Compare the pair counts with a large alternating sum or with the two truncations. -/
namespace Erdos176.Charges
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

def tiltedBill (k : ℕ) : Price where
  bill := cover k
  floor j := estimate k j - 2*((k:ℤ)+1)

lemma discard (hp : k+1=2*h) (hj : estimate k j ≤ load k h j f) :
    (tiltedBill k).floor j ≤ stock k h j f ((tiltedBill k).bill j) := by
  have hd := distinguished hp (model_binary k h f) (model_anti hp f)
  unfold load at hj
  rw [← sum_erase_add _ _ hd] at hj
  have hu : loadAt k h j f h ≤ 2*((k:ℤ)+1) := by
    unfold loadAt cover
    omega
  simp only [tiltedBill,stock,group]
  unfold loadAt at hj hu
  linarith only [hj,hu]

lemma alternatives (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hh : h%2=1) (hm : 8*M ≤ k+1) (hc : Nat.Coprime 3 (k+1)) (ok : Valid k M) :
    (tiltedBill k).Covers k h M f ∨ (light k).Covers k h M f := by
  by_cases hu : tilted k f ∨ (k:ℤ)+1 ≤ 2*imbalance (second k h f)
  · left
    intro j hj
    have hb := both_accounts safe hk hp hh (by omega : 4*(2*j+2) ≤ k+1) hc
    apply discard hp
    rcases hu with hu|hu
    · exact large_word hp hh (G:=maincol k f) (fun _ => safe.sign _)
        (large_total safe (by omega)) hu hb.1 ok hj
    exact large_word hp hh (second_binary safe.sign k h) (second_total safe (by omega) hp)
      hu hb.2 ok hj
  right
  unfold tilted at hu
  exact light_covers safe hk hp hh hm (by omega) (by omega)

#print axioms alternatives

end Erdos176.Charges
