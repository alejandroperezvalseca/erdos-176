import Erdos176.Trim.Shifts
import Erdos176.Trim.Compare

/-! Eliminate the size of the set of good even shifts without dividing
by the imbalance, which may be exactly half the period. -/
namespace Erdos176.Trim
open Finset Four Stability Cycle Grid Cap Center Interior
variable {k h i j v : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
set_option maxHeartbeats 850000

lemma cubic (p g : ℤ) (hp : 26 ≤ p) (hl : p ≤ 2*g) (hu : g ≤ p) :
    3*p^2*(4*g-p) ≤ 10*(g^3-g^2*p+g*p^2-4*g) := by
  have hx := mul_nonneg (show 0 ≤ 10*g+5*p by omega) (sq_nonneg (4*g-3*p))
  have hz := mul_nonneg (show 0 ≤ 2*p-2*g by omega) (sq_nonneg p)
  have he := mul_nonneg (show 0 ≤ p-26 by omega) (show 0 ≤ p+26 by omega)
  have ht := mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ p^2-640 by linarith only [he])
  linarith only [hx,hz,ht,hu]

lemma eliminate (p g e T a r W j : ℤ) (hp : 26 ≤ p) (hl : p ≤ 2*g) (hu : g ≤ p)
    (hj : 0 ≤ j) (hr : 0 ≤ r) (ht : p^2-4 ≤ 2*T) (he : 4*e=2*T-g^2)
    (hi : r*(e+(2*g-p)*a) ≤ W+(2*j+9)*p*r)
    (hy : r*T ≤ r*(e+p*a)+2*W+(8*j+22)*p*r) :
    r*(9*p^2-(620+200*j)*p) ≤ 60*W := by
  have h1 := mul_le_mul_of_nonneg_left hi (show 0 ≤ p by omega)
  have h2 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*g-p by omega)
  have h3 := mul_le_mul_of_nonneg_left ht (mul_nonneg hr (show 0 ≤ g by omega))
  have h4 := congrArg (fun z => r*(p-g)*z) he
  have h5 := mul_le_mul_of_nonneg_left (cubic p g hp hl hu) hr
  have ha : 0 ≤ p := by omega
  have hb : 0 ≤ p-g := by omega
  have h6 : 0 ≤ (j+1)*p*r*(p-g) := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < 4*g-p by omega)
  linarith only [h1,h2,h3,h4,h5,h6]

def tilted (k : ℕ) (f : ℕ → ℤ) := (k:ℤ)+1 ≤ 2*imbalance (maincol k f)

lemma heavy_rows (safe : Safe (k^2) k f) (hk : 25 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hc : Nat.Coprime 3 (k+1)) (hl : tilted k f) (hj : 4*(2*j+2) ≤ k+1) :
    Residual.lower k 9 620 200 0 j ≤ 60*variance k j f := by
  let u := model k h f
  let F := maincol k f
  have hw : binary u := model_binary k h f
  have ha : anti u h := model_anti hp f
  have hg : binary F := fun _ => safe.sign _
  have hx := sum_limit (flipped_binary hg) 0
  have hx' := (delta_bounds (flipOdd F) 0).1
  have hy := tilt_count hp hw ha hh hg
  have hz := missing_mass hp hw ha hg
  have he := even_total hp hw ha hh hg
  simp only [Nat.cast_add,Nat.cast_one] at hx hy hz
  have hr : 0 ≤ (k:ℤ)-4*j-3 := by omega
  have hi := primary safe (by omega) hp hh hj
  have hs := secondary safe (by omega) hp hh hj hc
  unfold Residual.lower Residual.factor
  rw [sub_zero]
  refine eliminate _ (imbalance F) (amount F (doubles u)) (amount F univ)
    (evenFirst u).card _ _ _ (by omega) hl ?_ (by omega) hr
    (large_total safe (by omega)) he ?_ ?_
  · unfold imbalance
    omega
  · exact (mul_le_mul_of_nonneg_left hy hr).trans hi
  · dsimp only [u,F] at *
    linarith only [mul_le_mul_of_nonneg_left hz hr,hs]

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

lemma heavy_case (safe : Safe (k^2) k f) (hk : 473 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hc : Nat.Coprime 3 (k+1)) (hl : tilted k f) : False := by
  exact by_strip (L:=11) (M:=19) (A:=66) (d:=60) (r:=9) (a:=fun _ => 620) (b:=200) (c:=0)
    safe (by decide) hk (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by intro;dsimp only;decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ hj => heavy_rows safe (by omega) hp hh hc hl hj) (by decide)

end Erdos176.Trim

#print axioms Erdos176.Trim.heavy_case
