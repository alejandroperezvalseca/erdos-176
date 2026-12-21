import Erdos176.Layers.Reading

/-! Assign the sampled rows at positive slots to the norm, and save the rest at slot one. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def termIn (k j i : ℕ) (f : ℕ → ℤ) := if 0 < i ∧ i<j then amountIn k j i f else 0
def past (k M j : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range M, termIn k j i f
def credit (k M j : ℕ) (f : ℕ → ℤ) :=
  3*reserve k j f-12*amountIn k j 0 f-4*amountOut k j f-24*past k M j f

lemma entry_nonneg (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : j≤k)
    (i : ℕ) : 0 ≤ termIn k j i f := by
  unfold termIn
  split
  · exact in_nonneg safe hk hj (by omega)
  exact le_rfl

lemma past_total (hl : 0 < j) (hm : j<M) (k : ℕ) (f : ℕ → ℤ) :
    past k M j f+amountIn k j 0 f = ∑ i ∈ range j, amountIn k j i f := by
  have he : past k M j f = ∑ i ∈ range j, termIn k j i f := by
    symm
    apply sum_subset (range_mono hm.le)
    intro i _ hi
    simp [termIn,show ¬i<j from fun h => hi (mem_range.mpr h)]
  have ht (i : ℕ) (hi : i ∈ range j) :
      termIn k j i f+(if i=0 then amountIn k j 0 f else 0)=amountIn k j i f := by
    by_cases h : i=0
    · simp [h,termIn]
    simp [termIn,h,show 0 < i by omega,mem_range.mp hi]
  have hs := sum_congr rfl ht
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr hl),← he] at hs
  exact hs

lemma credit_nonneg (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hm : 2*M ≤ k) (hj : j<M)
    (hl : 0 < j) : 0 ≤ credit k M j f := by
  have hh := reserve_lower safe hk (by omega : 2*j<k) hl
  rw [← past_total hl hj] at hh
  unfold credit
  linarith only [hh,in_nonneg safe hk (by omega) hl,out_nonneg safe hk (by omega) hl]

lemma first_credit (safe : Safe (k^2) k f) (hk : 3 ≤ k) (hm : 1 < M) :
    0 ≤ reserve k 1 f ∧ 3*reserve k 1 f ≤ 2*credit k M 1 f := by
  have hh := reserve_lower safe (by omega) (by omega : 2*1<k) (by decide)
  have he := past_total (by decide : 0<1) hm k f
  simp only [sum_range_one] at hh he
  have ha := in_nonneg safe (by omega) (by omega : 1 ≤ k) (by decide : 0<1)
  have hb := out_nonneg safe (by omega) (by omega : 1 ≤ k) (by decide : 0<1)
  unfold credit
  constructor <;> linarith only [hh,he,ha,hb]

end Erdos176.Layers
