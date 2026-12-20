import Erdos176.Cycle.Prefix
import Erdos176.Cycle.Count
import Erdos176.Cycle.Mixed

/-! Every opposite pair contributes three units to the combined count. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


def joint (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (i j : ℕ) :=
  mixed w (maincol k f) i j + (3*firstCost k w f i j+restCost k w f i j) + 3*margin k i

lemma joint_pos (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (i j : ℕ) :
    0 ≤ joint k w f i j := by
  unfold joint
  have := mixed_nonneg w (maincol k f) i j
  have := first_nonneg w f i j
  have := rest_nonneg w f i j
  have := margin_nonneg k i
  omega

lemma orient_joint (safe : Safe (k^2) k f) (hk : 5 ≤ k)
    (w : ZMod (k+1) → ℤ) (i j : ℕ) (hi : i<k) (hj : j<k)
    (hne : f (i*(k+1)) ≠ f (j*(k+1)))
    (hs : ap k (path k f i j) 1 1 = f (i*(k+1))) : 3 ≤ joint k w f i j := by
  have h0 := hit_nonneg w (maincol k f) i j
  have h1 := short_nonneg w (maincol k f) i j
  have h2 := first_nonneg w f i j
  have h3 := rest_nonneg w f i j
  have h4 := margin_nonneg k i
  unfold joint mixed
  by_cases hd : deep k i
  · by_cases hb : firstCost k w f i j = 0
    · have hh : active k i j := ⟨hd,by intro h; exact hne (by rw [h])⟩
      obtain ⟨ha,he,_⟩ := prefix_two safe hk hh hj hs hb
      have hh1 : shortHit w (maincol k f) i j = 1 := by
        rw [shortHit,if_pos ha,direction,maincol,val_cast i (by omega),if_pos he.symm,
          maincol,val_cast j (by omega),gap,if_neg hne]
      by_cases hr : restCost k w f i j = 0
      · have hp := prefix_four safe hk hh hj hs hb hr
        have hh2 : hit w (maincol k f) i j = 1 := by
          rw [hit,if_pos hp,direction,maincol,val_cast i (by omega),if_pos he.symm,
            maincol,val_cast j (by omega),gap,if_neg hne]
        omega
      · omega
    · omega
  · have hh : 1 ≤ margin k i := by
      unfold deep at hd
      unfold margin
      split <;> split <;> omega
    omega

lemma pair_joint (safe : Safe (k^2) k f) (hk : 5 ≤ k) (ho : k%2=1)
    (w : ZMod (k+1) → ℤ) (i j : ℕ) (hi : i<k) (hj : j<k) :
    3*gap (f (i*(k+1))) (f (j*(k+1))) ≤ joint k w f i j+joint k w f j i := by
  have h1 := joint_pos w f i j
  have h2 := joint_pos w f j i
  unfold gap
  split
  · omega
  · rename_i hne
    have hn : i≠j := by intro h; exact hne (by rw [h])
    have hs := at_one safe ho hi hj hn
    have hx : ap k (path k f i j) 1 1 = f (i*(k+1)) ∨
        ap k (path k f j i) 1 1 = f (j*(k+1)) := by
      rw [← sum_symmetric k f i j]
      have := safe.sign (i*(k+1))
      have := safe.sign (j*(k+1))
      unfold sign at hs
      omega
    rcases hx with hh|hh
    · have := orient_joint safe hk w i j hi hj hne hh
      omega
    · have := orient_joint safe hk w j i hj hi (Ne.symm hne) hh
      omega

lemma joint_lower (safe : Safe (k^2) k f) (hk : 5 ≤ k) (ho : k%2=1)
    (w : ZMod (k+1) → ℤ) :
    3*((k:ℤ)^2-1) ≤ 4*(∑ i ∈ range k, ∑ j ∈ range k, joint k w f i j) := by
  have hh := sum_le_sum (s:=range k) (fun i hi => sum_le_sum (s:=range k) (fun j hj =>
    pair_joint safe hk ho w i j (mem_range.mp hi) (mem_range.mp hj)))
  simp only [← mul_sum,sum_add_distrib] at hh
  conv at hh => rhs; rhs; rw [sum_comm]
  linarith only [hh,main_bound safe (by omega)]

lemma distance_lower (safe : Safe (k^2) k f) (hk : 5 ≤ k) (ho : k%2=1)
    {h : ℕ} (hp : k+1=2*h) (hc : Nat.Coprime 3 (k+1))
    (w : ZMod (k+1) → ℤ) (hw : binary w) (ha : anti w h) :
    (k:ℤ)^2 ≤ 52*distance k w f + 76*k + 5 := by
  have hg : binary (maincol k f) := fun i => safe.sign _
  have hx := mixed_limit hp hw ha hg k (by omega)
  rw [Nat.cast_add,Nat.cast_one] at hx
  have hb := joint_cost w f hp hw ha hc hk
  have hm := sum_margin (show 3 ≤ k by omega)
  have he := joint_lower safe hk ho w
  simp only [joint,sum_add_distrib,← mul_sum] at he hb
  linarith only [hx,hb,hm,he]


end Erdos176.Cycle
