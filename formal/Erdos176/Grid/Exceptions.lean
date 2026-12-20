import Erdos176.Grid.Across
import Erdos176.Grid.Read

/-! Account for crossings at which a cyclic test fails, with the grid and the six end indices as exceptions. -/
namespace Erdos176.Grid
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable {i j : ℕ} {w : ZMod (k+1) → ℤ}

lemma failure_estimate (safe : Safe (k^2) k f) (hk : 5 ≤ k)
    (hi : i<k) (hj : j<k) (c : ℤ) (hc : 0 ≤ c) (S : Finset (ZMod (k+1)))
    (hf : active k i j → ap k (Cycle.path k f i j) 2 1 = w (diff k i j) →
      diff k i j ∈ S → 1 ≤ c) :
    4*failed w (maincol k f) S i j ≤ 4*c+turn k f i j+4*margin k i := by
  have hh := turn_cases safe (by omega) hi hj
  have hm := margin_nonneg k i
  simp only [failed,crosses,direction,maincol,val_cast (p:=k+1) i (by omega),
    val_cast (p:=k+1) j (by omega),gap]
  split
  · rename_i hs
    split
    · rename_i he
      split
      · omega
      · rename_i hn
        by_cases hd : deep k i
        · by_cases ht : turn k f i j<4
          · have hne : i≠j := by intro h; exact hn (by rw [h])
            have hx := hf ⟨hd,hne⟩ ((hh.2 hn ht).trans he) hs
            omega
          · omega
        · have hb : 1 ≤ margin k i := by
            unfold deep at hd
            unfold margin
            split <;> split <;> omega
          omega
    · omega
  · omega

lemma sum_failures (safe : Safe (k^2) k f) (hk : 5 ≤ k)
    (S : Finset (ZMod (k+1))) (c : ℕ → ℕ → ℤ) (hc : ∀ i j, 0 ≤ c i j)
    (hf : ∀ i j, j<k → active k i j → ap k (Cycle.path k f i j) 2 1 = w (diff k i j) →
      diff k i j ∈ S → 1 ≤ c i j) :
    square k (failed w (maincol k f) S) ≤ (∑ i ∈ range k, ∑ j ∈ range k, c i j)+7*(k:ℤ) := by
  have hx := sum_le_sum (s:=range k) (fun i hi => sum_le_sum (s:=range k) (fun j hj =>
    failure_estimate (w:=w) safe hk (mem_range.mp hi) (mem_range.mp hj) _ (hc i j)
      S (hf i j (mem_range.mp hj))))
  simp only [← mul_sum,sum_add_distrib] at hx
  unfold square
  linarith only [hx,sum_margin (show 3 ≤ k by omega),turn_total safe]


end Erdos176.Grid
