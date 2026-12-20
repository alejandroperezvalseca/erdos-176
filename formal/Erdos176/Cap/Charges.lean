import Erdos176.Cap.Single
import Erdos176.Cap.Border

/-! All the fees and all the incomplete rows are charged only once. -/
namespace Erdos176.Cap
open Finset Four Stability Cycle Grid
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable {w : ZMod (k+1) → ℤ}

lemma fees_nonneg (safe : Safe (k^2) k f) (hk : 2 ≤ k) (d : ZMod (k+1)) :
    0 ≤ fees k f d := by
  apply sum_nonneg
  intro i hi
  apply sum_nonneg
  intro j hj
  have hh := (turn_cases safe hk (mem_range.mp hi) (mem_range.mp hj)).1
  have hm := margin_nonneg k i
  unfold fee
  split <;> omega

lemma sum_fees (safe : Safe (k^2) k f) (hk : 3 ≤ k) (S : Finset (ZMod (k+1))) :
    (∑ d ∈ S, fees k f d) ≤ 28*(k:ℤ) := by
  have hs : (∑ d ∈ S, fees k f d) ≤ ∑ d, fees k f d :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun d _ _ => fees_nonneg safe (by omega) d)
  apply le_trans hs
  unfold fees
  rw [sum_comm]
  have he (i : ℕ) : (∑ d, ∑ j ∈ range k, fee k f d i j) =
      ∑ j ∈ range k, (turn k f i j+4*margin k i) := by
    rw [sum_comm]
    simp [fee]
  simp_rw [he,sum_add_distrib,← mul_sum]
  linarith only [turn_total safe,sum_margin (k:=k) hk]

lemma steps_add (S : Finset (ZMod (k+1))) :
    (∑ d ∈ S, countStep k w f d) = Grid.square k (failed w (maincol k f) S) := by
  unfold countStep Grid.square
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [failed]

lemma single_limit (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hw : binary w)
    {d : ZMod (k+1)} (hd : d ∈ initial w) :
    limited (maincol k f) d ≤ unitCost k w f d+unitCost k w f (step2 d)+fees k f d+
      2*delta (maincol k f) d-4*countStep k w f d := by
  have hg : binary (maincol k f) := fun _ => safe.sign _
  have hx := (border_count hw hg {d}).1
  rw [amount,sum_singleton] at hx
  change 2*countStep k w f d ≤ _ at hx
  have hc := one_charge safe hk hd
  have he := fees_nonneg safe (by omega) d
  have hm := misses_nonneg w f d.val
  have hm' := misses_nonneg w f (step2 d).val
  unfold limited unitCost
  omega

lemma charge_volume (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hw : binary w) :
    volume (maincol k f) (initial w) ≤
      (∑ d ∈ initial w, (unitCost k w f d+unitCost k w f (step2 d)))+36*(k:ℤ) := by
  have hg : binary (maincol k f) := fun _ => safe.sign _
  have hh := sum_le_sum (s:=initial w) (fun _ hd => single_limit safe hk hw hd)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,steps_add] at hh
  have he := (border_count hw hg (initial w)).2
  unfold amount at he
  rw [volume,sum_add_distrib]
  linarith only [he,hh,sum_fees safe (by omega) (initial w)]


end Erdos176.Cap
