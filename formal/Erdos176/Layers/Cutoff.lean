import Erdos176.Layers.Upper
import Erdos176.Layers.Norm
import Erdos176.Layers.Seven

/-! The seven lengths left between 157 and the previous cutoff. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

lemma apply_kit (safe : Safe (k^2) k f) (hk : 163 ≤ k) (hp : k+1=2*h)
    (ok : Ready (kit k) k (multipliers k)) (floors : ℕ → ℤ)
    (hf : ∀ j, 4*(2*j+2) ≤ k+1 →
      floors j ≤ paid (row (kit k) k (multipliers k) j) k h j f)
    (hx : 0 < margin k floors) : False := by
  have hv (i : ℕ) : 0 ≤ (kit k).v i := by
    change 0 ≤ Bias.weight (weightsV k) i
    unfold Bias.weight
    split <;> simp
  have hz : (kit k).v 0=0 := by simp [kit,Bias.probes,Bias.weight]
  have hm := ok.2.1
  refine impossible safe (by omega) hp ok (fun _ => Nat.cast_nonneg _) coeffU_sum hv hz
    (norm safe (by omega) (by omega) hv hz ?_) floors hf (sub_pos.mp hx)
  exact fun j hj => (ok.2.2.2.2.2.2.2.2.1 j hj).1

lemma four (safe : Safe (k^2) k f) (hk : 163 ≤ k) (he : k%4=3)
    (ok : Ready (kit k) k (multipliers k)) (hx : 0 < margin k (evenFloor k)) : False := by
  have hp : k+1=2*((k+1)/2) := by omega
  exact apply_kit safe hk hp ok (evenFloor k) (fun _ hj =>
    even_paid safe (by omega) hp (by omega) hj _ _) hx

lemma two (safe : Safe (k^2) k f) (hk : 163 ≤ k) (he : k%4=1)
    (hc : Nat.Coprime 3 (k+1)) (ok : Ready (kit k) k (multipliers k))
    (hx : 0 < margin k (heavyFloor k)) (hy : 0 < margin k (biasFloor k)) : False := by
  have hp : k+1=2*((k+1)/2) := by omega
  rcases odd_floors safe hk hp (by omega) hc (kit k) (multipliers k) with hh|hh
  · exact apply_kit safe hk hp ok (heavyFloor k) hh hx
  exact apply_kit safe hk hp ok (biasFloor k) hh hy

#print axioms two
#print axioms four

end Erdos176.Layers
