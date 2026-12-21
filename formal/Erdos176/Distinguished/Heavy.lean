import Erdos176.Distinguished.Light
import Erdos176.Distinguished.Cubic

/-! Use the same upper allowances on either diagonal, retaining the tighter second estimate. -/
namespace Erdos176.Distinguished
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000
open Truncation

lemma short_cost (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1) (hc : Nat.Coprime 3 (k+1)) :
    ((k:ℤ)-4*j-3)*amount (second k h f) (oddFail (model k h f)) ≤
      2*variance k j f + (2*(j:ℤ)+10)*((k:ℤ)+1)*((k:ℤ)-4*j-3) := by
  let u := model k h f
  have hs := oddFail_sep hp (model_binary k h f) (model_anti hp f) hh
  have hn := Diagonal.at_most_half hp hs
  have he := sum_le_sum (s:=oddFail u) (fun d hd => all_charge safe hk hp j hd)
  simp only [sum_add_distrib,← mul_sum] at he
  have ht := moved_four safe (by omega) hp hh hj hc hs
  have hx := plain_second safe (by omega) hp (by omega : j+3 ≤ k-1) u (second k h f) hn
  rw [Nat.cast_add,Nat.cast_ofNat] at hx
  have hr : 0 ≤ (k:ℤ)-4*j-3 := by omega
  unfold amount
  dsimp only [u] at *
  linarith only [ht,mul_le_mul_of_nonneg_left he hr,mul_le_mul_of_nonneg_left hx hr]


def tiltedPrice (k j : ℕ) :=
  if j ≤ 10 then ((k:ℤ)-4*j-3)*refined ((k:ℤ)+1) (2*(buffer j:ℤ)+4) (2*(j:ℤ)+10) else 0

lemma heavy (safe : Safe (k^2) k f) (hk : 163 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hg : binary G) (ht : ((k:ℤ)+1)^2-4 ≤ 2*amount G univ)
    (hl : (k:ℤ)+1 ≤ 2*imbalance G)
    (hi : ((k:ℤ)-4*j-3)*amount G (initial (model k h f)) ≤
      variance k j f + (2*(buffer j:ℤ)+4)*((k:ℤ)+1)*((k:ℤ)-4*j-3))
    (hs : ((k:ℤ)-4*j-3)*amount G (oddFail (model k h f)) ≤
      2*variance k j f + (2*(j:ℤ)+10)*((k:ℤ)+1)*((k:ℤ)-4*j-3)) :
    tiltedPrice k j ≤ 20*variance k j f := by
  unfold tiltedPrice
  split_ifs with h10
  · let u := model k h f
    have hw : binary u := model_binary k h f
    have ha : anti u h := model_anti hp f
    have hx := sum_limit (flipped_binary hg) 0
    have hx' := (delta_bounds (flipOdd G) 0).1
    have hy := tilt_count hp hw ha hh hg
    have hz := missing_mass hp hw ha hg
    have he := even_total hp hw ha hh hg
    simp only [Nat.cast_add,Nat.cast_one] at hx hy hz
    have hr : 0 ≤ (k:ℤ)-4*j-3 := by omega
    refine two_costs _ (imbalance G) (amount G (doubles u)) (amount G univ)
      (evenFirst u).card _ _ _ _ (by omega) hl ?_
      (by unfold buffer;omega) (by unfold buffer;omega) hr ht he ?_ ?_
    · unfold imbalance
      omega
    · exact (mul_le_mul_of_nonneg_left hy hr).trans hi
    · dsimp only [u] at *
      linarith only [mul_le_mul_of_nonneg_left hz hr,hs]
  exact mul_nonneg (by decide) (var_pos safe.sign _ _)

lemma first (safe : Safe (k^2) k f) (hk : 163 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hc : Nat.Coprime 3 (k+1)) (hl : tilted k f) (hj : 4*(2*j+2) ≤ k+1) :
    tiltedPrice k j ≤ 20*variance k j f := by
  have hr : 0 ≤ (k:ℤ)-4*j-3 := by omega
  have hu : 0 ≤ ((k:ℤ)+1)*((k:ℤ)-4*j-3) := by positivity
  refine heavy safe hk hp hh (G:=maincol k f) (fun _ => safe.sign _)
    (large_total safe (by omega)) hl ?_ ?_
  · have hi := primary_width safe (by omega) hp hh hj
    rw [show (buffer j:ℤ)=Trim.width j by unfold buffer Trim.width;push_cast;rfl]
    linarith only [hi,hu]
  linarith only [Diagonal.all_odd safe (by omega) hp hh hj hc,hu]

lemma moved (safe : Safe (k^2) k f) (hk : 163 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hc : Nat.Coprime 3 (k+1)) (hl : (k:ℤ)+1 ≤ 2*imbalance (second k h f))
    (hj : 4*(2*j+2) ≤ k+1) :
    tiltedPrice k j ≤ 20*variance k j f :=
  heavy safe hk hp hh (second_binary safe.sign k h) (second_total safe (by omega) hp)
    hl (moved_primary safe (by omega) hp hh hj) (short_cost safe (by omega) hp hh hj hc)

#print axioms first
#print axioms moved

end Erdos176.Distinguished
