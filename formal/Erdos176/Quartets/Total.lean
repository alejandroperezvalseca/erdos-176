import Erdos176.Quartets.Charge

/-! Collect the quartet charges using the multiplicity of the doubling map. -/
namespace Erdos176.Quartets
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def amountDue (p m : ℤ) := 12*m+4*min (2*m) p+4*min (4*m) p

lemma pay_doubles (hp : k+1=2*h) (hw : binary w) (ha : anti w h)
    (j : ℕ) (f : ℕ → ℤ) :
    (∑ d ∈ initial w, shared ((k:ℤ)+1) (pairCount k h j f (step2 d))) ≤
      2*∑ d ∈ initial w, shared ((k:ℤ)+1) (pairCount k h j f d) := by
  let H (d : ZMod (k+1)) := shared ((k:ℤ)+1) (pairCount k h j f d)
  have he (d : ZMod (k+1)) : 0 ≤ H d := by
    have := pairCount_ge f h j d
    unfold H shared
    omega
  have hh (d : ZMod (k+1)) : H (d+h) = H d := by unfold H;rw [opposite_count hp]
  have hx := sum_le_sum_of_subset_of_nonneg (f:=H) (subset_univ (doubles w)) (fun d _ _ => he d)
  rw [doubles,sum_image (inj_initial hp hw ha),
    ← half_split hp (initial_sep hp hw ha) (count_initial hp hw ha) H] at hx
  simp_rw [hh] at hx
  rw [two_mul]
  exact hx

def demand (k j : ℕ) :=
  3*((k:ℤ)+1)^2-12-24*((buffer j:ℤ)+j+3)*((k:ℤ)+1)

lemma total_due (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hh : h%2=0) (hj : 4*(2*j+2) ≤ k+1) :
    demand k j ≤ 2*∑ d ∈ initial (model k h f), amountDue ((k:ℤ)+1) (pairCount k h j f d) := by
  let u := model k h f
  have he := cover safe hk hp hh j
  have hd := pay_doubles hp (model_binary k h f) (model_anti hp f) j f
  have ht := balanced safe (by omega) hp hh (by unfold buffer;omega : buffer j ≤ k-1)
    (by omega : j ≤ k-1)
  have hx : (∑ d ∈ initial u, (single ((k:ℤ)+1) (pairCount k h j f d) +
      2*shared ((k:ℤ)+1) (pairCount k h j f d))) =
      4*∑ d ∈ initial u, amountDue ((k:ℤ)+1) (pairCount k h j f d) := by
    rw [mul_sum]
    exact sum_congr rfl fun d _ => by unfold single shared amountDue;ring
  simp only [bill,sum_add_distrib,← mul_sum] at he hx
  unfold demand
  dsimp only [u] at hx
  linarith only [he,hd,ht,hx]

end Erdos176.Quartets
