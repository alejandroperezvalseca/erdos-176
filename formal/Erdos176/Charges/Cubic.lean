import Erdos176.Charges.Diagonals

/-! Eliminate the number of unselected even shifts. The remaining variable is a bounded integer. -/
namespace Erdos176.Charges
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))} {G : ZMod (k+1) → ℤ}

def estimate (k j : ℕ) :=
  refined ((k:ℤ)+1) (2*(buffer j:ℤ)+4) (2*(j:ℤ)+10)/20

def testCubic (p g b c cost : ℤ) :=
  2*(4*g-p)*cost ≤ g^3-g^2*p+g*p^2-4*g-2*p*(b*p+c*(2*g-p))

instance (p g b c cost : ℤ) : Decidable (testCubic p g b c cost) := by
  unfold testCubic
  infer_instance

def Valid (k M : ℕ) :=
  ∀ j ∈ range M, ∀ g ∈ range (k+2), k+1 ≤ 2*g →
    testCubic ((k:ℤ)+1) g (2*(buffer j:ℤ)+4) (2*(j:ℤ)+10) (estimate k j)

instance (k M : ℕ) : Decidable (Valid k M) := by unfold Valid; infer_instance

lemma priced (p g e T a W b c cost : ℤ) (hp : 0 < p) (hl : p ≤ 2*g)
    (ht : p^2-4 ≤ 2*T) (he : 4*e=2*T-g^2) (hi : e+(2*g-p)*a ≤ W+b*p)
    (hy : T ≤ e+p*a+2*W+c*p) (ho : testCubic p g b c cost) : cost ≤ W := by
  have h1 := mul_le_mul_of_nonneg_left hi hp.le
  have h2 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*g-p by omega)
  have h3 := mul_le_mul_of_nonneg_left ht (show 0 ≤ g by omega)
  have h4 := congrArg (fun z => (p-g)*z) he
  apply le_of_mul_le_mul_left _ (show 0 < 4*g-p by omega)
  unfold testCubic at ho
  linarith only [h1,h2,h3,h4,ho]

lemma large_word (hp : k+1=2*h) (hh : h%2=1)
    (hg : binary G) (ht : ((k:ℤ)+1)^2-4 ≤ 2*amount G univ)
    (hl : (k:ℤ)+1 ≤ 2*imbalance G)
    (hi : Accounts k h j f G) (ok : Valid k M) (hj : j<M) :
    estimate k j ≤ load k h j f := by
  let u := model k h f
  have hw : binary u := model_binary k h f
  have ha : anti u h := model_anti hp f
  have hx := sum_limit (flipped_binary hg) 0
  have hx' := (delta_bounds (flipOdd G) 0).1
  have hy := tilt_count hp hw ha hh hg
  have hz := missing_mass hp hw ha hg
  have he := even_total hp hw ha hh hg
  simp only [Nat.cast_add,Nat.cast_one] at hx hy hz
  have hu : imbalance G ≤ (k:ℤ)+1 := by unfold imbalance;omega
  have ho := ok j (mem_range.mpr hj) (imbalance G).toNat (mem_range.mpr (by omega)) (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ imbalance G)] at ho
  refine priced _ _ _ _ (evenFirst u).card _ _ _ _ (by omega : (0:ℤ) < k+1)
    hl ht he (hy.trans hi.1) ?_ ho
  dsimp only [u] at hz ⊢
  linarith only [hz,hi.2]

#print axioms large_word

end Erdos176.Charges
