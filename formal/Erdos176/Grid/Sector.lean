import Erdos176.Cycle.Distance

/-! Opposite columns have numbers of discrepancies differing by at most two. -/
namespace Erdos176.Grid
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


def separate (S : Finset (ZMod p)) (h : ℕ) := ∀ d ∈ S, d+(h:ZMod p) ∉ S

def expenditure (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (S : Finset (ZMod (k+1))) :=
  ∑ x ∈ (range ((k-1)*(k+1))).filter (fun x : ℕ => (x:ZMod (k+1)) ∈ S), discrepancy w f x

variable {h : ℕ} {w : ZMod (k+1) → ℤ} {S : Finset (ZMod (k+1))}

lemma whole_limit (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (S : Finset (ZMod (k+1))) :
    expenditure k w f S ≤ distance k w f :=
  sum_le_sum_of_subset_of_nonneg (f:=discrepancy w f) (filter_subset _ _) (fun _ _ _ => (gap_bounds _ _).1)

lemma misses_nonneg (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (i : ℕ) :
    0 ≤ misses k w f i := sum_nonneg (fun _ _ => (gap_bounds _ _).1)

lemma within_two (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hw : binary w) (ha : anti w h) (i : ℕ) (hi : i<h) :
    |misses k w f i - misses k w f (h+i)| ≤ 2 := by
  have he := interlaced safe hk 2 h i (by decide) (by omega) hp.symm hi
  have hh : |col k f i+col k f (h+i)| ≤ 4 := by
    simpa [col,sum_range_succ,add_comm i h] using he
  rw [abs_le] at hh ⊢
  have h1 := misses_eq safe.sign hw (by omega) i
  have h2 := misses_eq safe.sign hw (by omega) (h+i)
  rw [Nat.cast_add,add_comm (h:ZMod (k+1)),ha] at h2
  rcases hw i with g|g <;> rw [g] at h1 h2 <;> norm_num at h1 h2 <;> omega

lemma sector_limit (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hw : binary w) (ha : anti w h) (hS : separate S h) :
    2*expenditure k w f S ≤ distance k w f + ((k:ℤ)+1) := by
  let c (i : ℕ) := if (i:ZMod (k+1)) ∈ S then misses k w f i else 0
  have he : expenditure k w f S = ∑ i ∈ range (k+1), c i := by
    rw [expenditure,sum_filter,blocks,sum_comm]
    apply sum_congr rfl
    intro i _
    have hcast (r : ℕ) : ((r*(k+1)+i:ℕ):ZMod (k+1)) = (i:ZMod (k+1)) := by
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]
    simp only [hcast]
    by_cases g : (i:ZMod (k+1)) ∈ S <;> simp only [c,g,if_true,if_false,misses,sum_const_zero]
  have hmain (i : ℕ) (hi : i ∈ range h) :
      2*(c i+c (h+i)) ≤ misses k w f i+misses k w f (h+i)+2 := by
    have := abs_le.mp (within_two safe hk hp hw ha i (mem_range.mp hi))
    have := misses_nonneg w f i
    have := misses_nonneg w f (h+i)
    unfold c
    split
    · rename_i h1
      have hh : ((h+i:ℕ):ZMod (k+1)) ∉ S := by
        rw [Nat.cast_add,add_comm (h:ZMod (k+1))]
        exact hS _ h1
      rw [if_neg hh]
      omega
    · split <;> omega
  have hh := sum_le_sum hmain
  simp only [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  have hl (g : ℕ → ℤ) :
      (∑ i ∈ range (k+1), g i)=(∑ i ∈ range h, g i)+∑ i ∈ range h, g (h+i) := by
    rw [show k+1=h+h by omega,sum_range_add]
  rw [he,distance_split,hl c,hl (misses k w f)]
  omega


end Erdos176.Grid
