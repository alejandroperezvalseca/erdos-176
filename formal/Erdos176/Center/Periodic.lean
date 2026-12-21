import Erdos176.Center.Moving
import Erdos176.Center.Squares
import Erdos176.Grid.Across

/-! On a row of signed steps, the column means sum to a periodic function with only one term missing. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {i j b : ℕ} {x s : ℤ}

def around (k i : ℕ) (f : ℕ → ℤ) (b : ℕ) (s : ℤ) :=
  ∑ d : ZMod (k+1), column k i f ((b:ZMod (k+1))-s*d).val

lemma around_steps (k i : ℕ) (f : ℕ → ℤ) (x s : ℤ) :
    (∑ d ∈ steps k x, column k i f (index k (x-s*d))) =
    around k i f (index k x) s-column k i f (index k (x-s*((k:ℤ)-x/k))) := by
  let F (d : ZMod (k+1)) := column k i f ((x:ZMod (k+1))-s*d).val
  let c : ZMod (k+1) := ↑(x/k)
  have he : (∑ a ∈ range (k+1), F ((a:ZMod (k+1))-c))=around k i f (index k x) s := by
    have hh := Grid.sum_range_cycle (fun a : ZMod (k+1) => F (a-c))
    rw [hh]
    have hi : (∑ a, F (a-c))=∑ a, F a :=
      Fintype.sum_equiv (Equiv.subRight c) _ _ (by intro a;rfl)
    rw [hi]
    simp only [F,around,index,ZMod.natCast_zmod_val]
  rw [sum_range_succ] at he
  rw [sum_steps,eq_sub_iff_add_eq]
  simp only [index,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  exact he

lemma row_cross_shift (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hx : core k j x) (hj : j≤k) (ht : -(k:ℤ) ≤ s) (hu : s ≤ j) (hn : s ≠ 0) :
    (∑ d ∈ used k x, contrast k j f x*contrast k i f (x-s*d)) ≤
    (height k i:ℤ)*magnitude k j f x +
      contrast k j f x*(column k i f (index k x)-around k i f (index k x) s) := by
  let t := s
  let a := (height k i:ℤ)
  let F (u : ℤ) := column k i f (index k u)
  let y := x-t*((k:ℤ)-x/k)
  have huv := abs_le.mp (row_balance safe hk hx hj (s:=-t) (by unfold t;omega) (by unfold t;omega)
    (by unfold t;omega))
  simp only [neg_mul,← sub_eq_add_neg] at huv
  have hc : -a ≤ F y ∧ F y ≤ a := abs_le.mp (column_bound safe.sign k i _)
  have hp := magnitude_nonneg safe.sign k j x
  have ha : 0 ≤ a := by unfold a;omega
  have hl : contrast k j f x*(a*((∑ d ∈ steps k x, atIdx f (x-t*d))-atIdx f x)+F y) ≤
      a*magnitude k j f x := by
    rw [contrast_eq safe.sign]
    rcases at_sign safe.sign x with h|h
    · rw [h,one_mul,mul_comm a (magnitude _ _ _ _)]
      apply mul_le_mul_of_nonneg_left _ hp
      linarith only [hc.2,mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr huv.2)]
    · rw [h,neg_one_mul,mul_comm a (magnitude _ _ _ _),neg_mul,← mul_neg]
      apply mul_le_mul_of_nonneg_left _ hp
      linarith only [hc.1,mul_nonneg ha (show 0 ≤ (∑ d ∈ steps k x, atIdx f (x-t*d))-(-1) by omega)]
  rw [← mul_sum,sum_used hk (core_in hx)]
  have he : (∑ d ∈ steps k x, contrast k i f (x-t*d)) =
      a*(∑ d ∈ steps k x, atIdx f (x-t*d))-around k i f (index k x) t+F y := by
    simp only [contrast,sum_sub_distrib,← mul_sum,around_steps]
    unfold a F y
    ring
  change contrast k j f x*((∑ d ∈ steps k x, contrast k i f (x-t*d))-contrast k i f (x-t*0)) ≤ _
  rw [he,mul_zero,sub_zero]
  have hx' : contrast k i f x=a*atIdx f x-F x := rfl
  rw [hx']
  change _ ≤ a*magnitude k j f x+contrast k j f x*(F x-around k i f (index k x) t)
  linarith only [hl]

lemma col_cross_shift (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : j≤k) (ht : -(k:ℤ) ≤ s) (hu : s ≤ j) (hn : s ≠ 0)
    (hb : b<k+1) :
    (∑ r ∈ range (height k j), ∑ d ∈ used k (cell k j b r),
      contrast k j f (cell k j b r)*contrast k i f (cell k j b r-s*d)) ≤
    (height k i:ℤ)*spread k j f b := by
  have hh := sum_le_sum (s:=range (height k j)) (fun _ hr =>
    row_cross_shift (i:=i) safe hk (cell_core hb (mem_range.mp hr)) hj ht hu hn)
  simp only [cell_index hb,sum_add_distrib,← mul_sum,← sum_mul,mag_sum j f hb,contrast_sum j f hb,
    zero_mul,add_zero] at hh
  simpa only [← mul_sum] using hh

lemma row_cross (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hx : core k j x) (hj : j≤k) (hi : i<j) :
    (∑ d ∈ used k x, contrast k j f x*contrast k i f (x-((j:ℤ)-i)*d)) ≤
    (height k i:ℤ)*magnitude k j f x +
      contrast k j f x*(column k i f (index k x)-around k i f (index k x) (j-i:ℤ)) := by
  exact row_cross_shift safe hk hx hj (by omega) (by omega) (by omega)

lemma col_cross (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : j≤k) (hi : i<j)
    (hb : b<k+1) :
    (∑ r ∈ range (height k j), ∑ d ∈ used k (cell k j b r),
      contrast k j f (cell k j b r)*contrast k i f (cell k j b r-((j:ℤ)-i)*d)) ≤
    (height k i:ℤ)*spread k j f b := by
  exact col_cross_shift safe hk hj (by omega) (by omega) (by omega) hb

end Erdos176.Center
