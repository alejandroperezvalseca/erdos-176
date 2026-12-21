import Erdos176.Smooth.Settings

/-! The three short arithmetic progressions of lengths for the strip arguments. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Interior
set_option maxRecDepth 8192

def evenPrice (k j : ℕ) := Residual.lower k 1 (42+16*((2-j:ℕ):ℤ)) 16 0 j
def lightPrice (k j : ℕ) := Residual.lower k 1 (45+18*((2-j:ℕ):ℤ)) 18 9 j
def heavyPrice (k j : ℕ) := Residual.lower k 9 620 200 0 j

lemma even_test : ∀ i ∈ range 27,
    valid (271+4*i) 11 33 3050 8 (evenPrice (271+4*i)) := by decide +kernel

lemma light_test : ∀ i ∈ range 33,
    valid (293+4*i) 12 33 3100 9 (lightPrice (293+4*i)) := by decide +kernel

lemma heavy_test : ∀ i ∈ range 33,
    valid (293+4*i) 10 36 2950 60 (heavyPrice (293+4*i)) := by decide +kernel

lemma even_half (safe : Safe (k^2) k f) (hk : 268 ≤ k) (hu : k < 376) (hp : k+1=2*h)
    (hh : h%2=0) : False := by
  have ht := even_test ((k-271)/4) (mem_range.mpr (by omega))
  rw [show 271+4*((k-271)/4)=k by omega] at ht
  exact apply_valid safe (by omega) ht (fun _ hj => Trim.even_rows safe (by omega) hp hh hj)

lemma light_case (safe : Safe (k^2) k f) (hk : 292 ≤ k) (hu : k < 422) (hp : k+1=2*h)
    (hh : h%2=1) (hl : low k h f) : False := by
  have ht := light_test ((k-293)/4) (mem_range.mpr (by omega))
  rw [show 293+4*((k-293)/4)=k by omega] at ht
  exact apply_valid safe (by omega) ht (fun _ hj => Trim.light_rows safe (by omega) hp hl hj)

lemma heavy_case (safe : Safe (k^2) k f) (hk : 292 ≤ k) (hu : k < 422) (hp : k+1=2*h)
    (hh : h%2=1) (hc : Nat.Coprime 3 (k+1)) (hl : Trim.tilted k f) : False := by
  have ht := heavy_test ((k-293)/4) (mem_range.mpr (by omega))
  rw [show 293+4*((k-293)/4)=k by omega] at ht
  exact apply_valid safe (by omega) ht
    (fun _ hj => Trim.heavy_rows safe (by omega) hp hh hc hl hj)

#print axioms even_half
#print axioms light_case
#print axioms heavy_case

end Erdos176.Smooth
