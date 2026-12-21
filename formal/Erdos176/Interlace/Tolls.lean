import Erdos176.Interlace.Direction
import Erdos176.Interlace.Lines

/-! The two grids together have fewer than three half-periods of exceptional ordered pairs. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def faultAt (k L : ℕ) (g : ℕ → ℤ) (i v : ℕ) :=
  if i<L then if v<L then badWay k g i v else 0 else 0

def penalty (k L : ℕ) (g : ℕ → ℤ) (d : ZMod (k+1)) (i v : ℕ) :=
  if Grid.diff k i v = d then faultAt k L g i v else 0

def totalFee (k L : ℕ) (g : ℕ → ℤ) (d : ZMod (k+1)) :=
  ∑ i ∈ range k, ∑ v ∈ range k, penalty k L g d i v

lemma penalty_ge (g : ℕ → ℤ) (L i v : ℕ) (d : ZMod (k+1)) : 0 ≤ penalty k L g d i v := by
  unfold penalty faultAt badWay
  split_ifs <;> decide

lemma fee_ge (g : ℕ → ℤ) (L : ℕ) (d : ZMod (k+1)) : 0 ≤ totalFee k L g d :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => penalty_ge _ _ _ _ _

lemma total_fee (safe : Safe (k^2) k f) (ho : k%2=1) (hf : Fits k a L)
    (S : Finset (ZMod (k+1))) :
    2*(∑ d ∈ S, totalFee k L (move a f) d) ≤
      ∑ i ∈ range L, ∑ v ∈ range L, turn k (move a f) i v := by
  let g := move a f
  have hs : (∑ d ∈ S, totalFee k L g d) ≤ ∑ d, totalFee k L g d :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun d _ _ => fee_ge g L d)
  have he (i : ℕ) : (∑ d, ∑ v ∈ range k, penalty k L g d i v) =
      ∑ v ∈ range k, faultAt k L g i v := by
    rw [sum_comm]
    simp [penalty]
  have hr : (range k).filter (fun i => i<L) = range L := by
    have := hf.small
    ext x; simp only [mem_filter,mem_range];omega
  have hh : (∑ d, totalFee k L g d) =
      ∑ i ∈ range L, ∑ v ∈ range L, badWay k g i v := by
    unfold totalFee
    rw [sum_comm]
    simp_rw [he]
    conv_rhs => arg 1; rw [← hr]
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro i _
    by_cases hi : i<L
    · simp only [faultAt,if_pos hi]
      rw [← sum_filter,hr]
    simp [faultAt,hi]
  have ht := sum_le_sum (s:=range L) fun i hi => sum_le_sum (s:=range L) fun v hv =>
    badWays safe ho hf (mem_range.mp hi) (mem_range.mp hv)
  simp only [sum_add_distrib] at ht
  conv_lhs at ht => rhs; rw [sum_comm]
  rw [hh] at hs
  dsimp only [g] at hs
  linarith only [hs,ht]

lemma first_fees (safe : Safe (k^2) k f) (hp : k+1=2*h) (S : Finset (ZMod (k+1))) :
    (∑ d ∈ S, totalFee k k f d) ≤ 2*(k:ℤ) := by
  have he : move 0 f=f := by ext x; simp [move]
  have hx := total_fee safe (by omega) (zero_fits (k:=k) (by omega)) S
  rw [he] at hx
  linarith only [hx,turn_total safe]

lemma second_fees (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (S : Finset (ZMod (k+1))) :
    (∑ d ∈ S, totalFee k (k-1) (move h f) d) ≤ 4*((k:ℤ)-1) := by
  have hx := total_fee safe (by omega) (half_fits hk hp) S
  linarith only [hx,strip_turns safe hk (a:=h) (by omega)]

end Erdos176.Interlace
