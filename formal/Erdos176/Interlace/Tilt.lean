import Erdos176.Interlace.Charges
import Erdos176.Interlace.Shifted

/-! The estimate for a large alternating sum on the second diagonal. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

lemma moved_primary (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1) :
    ((k:ℤ)-4*j-3)*amount (second k h f) (initial (model k h f)) ≤
      variance k j f + (2*(buffer j:ℤ)+4)*((k:ℤ)+1)*((k:ℤ)-4*j-3) := by
  let u := model k h f
  have hw : binary u := model_binary k h f
  have ha : anti u h := model_anti hp f
  have hs : separate (doubles u) h := by
    unfold doubles
    rw [← times_two]
    exact even_sep hp hh _ 2 (Or.inl rfl)
  have he := moved_budget safe (by omega) hp hj hs
  have hi := moved_budget safe (by omega) hp hj (initial_sep hp hw ha)
  have hc := sum_le_sum (s:=initial u) fun d hd =>
    initial1 safe hk hp (by unfold buffer;omega : j ≤ buffer j) hd
  have ht := plain_second safe (by omega) hp (by unfold buffer;omega : buffer j ≤ k-1) u
    (second k h f) (count_initial hp hw ha).le
  simp only [sum_add_distrib,← mul_sum] at hc
  rw [doubles,sum_image (inj_initial hp hw ha)] at he
  have hr : 0 ≤ (k:ℤ)-4*j-3 := by omega
  unfold amount
  dsimp only [u] at *
  linarith only [he,hi,mul_le_mul_of_nonneg_left hc hr,mul_le_mul_of_nonneg_left ht hr]

lemma moved_secondary (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1) (hc : Nat.Coprime 3 (k+1)) :
    ((k:ℤ)-4*j-3)*amount (second k h f) (oddFail (model k h f)) ≤
      2*variance k j f + 2*(2*(buffer j:ℤ)+4)*((k:ℤ)+1)*((k:ℤ)-4*j-3) := by
  let u := model k h f
  have hs := oddFail_sep hp (model_binary k h f) (model_anti hp f) hh
  have hn := Diagonal.at_most_half hp hs
  have he := sum_le_sum (s:=oddFail u) (fun d hd => all_charge safe hk hp j hd)
  simp only [sum_add_distrib,← mul_sum] at he
  have ht := moved_four safe (by omega) hp hh hj hc hs
  have hx := plain_second safe (by omega) hp (by omega : j+3 ≤ k-1) u (second k h f) hn
  rw [Nat.cast_add,Nat.cast_ofNat] at hx
  have hr : 0 ≤ (k:ℤ)-4*j-3 := by omega
  have hb : 2*(j:ℤ)+10 ≤ 2*(2*(buffer j:ℤ)+4) := by unfold buffer;omega
  have hu := mul_le_mul_of_nonneg_right hb (show 0 ≤ ((k:ℤ)+1)*((k:ℤ)-4*j-3) by positivity)
  unfold amount
  dsimp only [u] at *
  linarith only [ht,mul_le_mul_of_nonneg_left he hr,mul_le_mul_of_nonneg_left hx hr,hu]

lemma moved_rows (safe : Safe (k^2) k f) (hk : 25 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hc : Nat.Coprime 3 (k+1)) (hl : (k:ℤ)+1 ≤ 2*imbalance (second k h f))
    (hj : 4*(2*j+2) ≤ k+1) :
    ((k:ℤ)-4*j-3)*(3*((k:ℤ)+1)^2-20*(2*(buffer j:ℤ)+4)*((k:ℤ)+1)) ≤ 20*variance k j f := by
  let u := model k h f
  let F := second k h f
  have hw : binary u := model_binary k h f
  have ha : anti u h := model_anti hp f
  have hg : binary F := second_binary safe.sign k h
  have hx := sum_limit (flipped_binary hg) 0
  have hx' := (delta_bounds (flipOdd F) 0).1
  have hy := tilt_count hp hw ha hh hg
  have hz := missing_mass hp hw ha hg
  have he := even_total hp hw ha hh hg
  simp only [Nat.cast_add,Nat.cast_one] at hx hy hz
  have hr : 0 ≤ (k:ℤ)-4*j-3 := by omega
  have hi := moved_primary safe (by omega) hp hh hj
  have hs := moved_secondary safe (by omega) hp hh hj hc
  refine Diagonal.clean _ (imbalance F) (amount F (doubles u)) (amount F univ)
    (evenFirst u).card _ _ (2*(buffer j:ℤ)+4) (by omega) hl ?_ hr
    (second_total safe (by omega) hp) he ?_ ?_
  · unfold imbalance
    omega
  · exact (mul_le_mul_of_nonneg_left hy hr).trans hi
  · dsimp only [u,F] at *
    linarith only [mul_le_mul_of_nonneg_left hz hr,hs]

end Erdos176.Interlace
