import Erdos176.Diagonal.Tilt
import Erdos176.Four.Interlace

/-! A second cyclic diagonal with two copies of a balancing sign. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def move (a : ℕ) (f : ℕ → ℤ) (x : ℕ) := f (a+x)

def pad (k h : ℕ) (f : ℕ → ℤ) := if 0 ≤ ap (k-1) f h (k+1) then (-1:ℤ) else 1

def extendWord (k h : ℕ) (f : ℕ → ℤ) (x : ℕ) :=
  if x < (k-1)*(k+1) then move h f x else pad k h f

def second (k h : ℕ) (f : ℕ → ℤ) := maincol k (extendWord k h f)

lemma moved (hf : Period.Signs f) (a : ℕ) : Period.Signs (move a f) := fun _ => hf _

lemma extended (hf : Period.Signs f) (k h : ℕ) : Period.Signs (extendWord k h f) := by
  intro x
  unfold extendWord
  split
  · exact hf _
  unfold pad
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma second_binary (hf : Period.Signs f) (k h : ℕ) : binary (second k h f) :=
  fun _ => extended hf k h _

lemma on_grid (hi : i<k-1) :
    second k h f i = Grid.diagonal k (move h f) i := by
  rw [second,maincol,val_cast i (by omega),extendWord,if_pos (Nat.mul_lt_mul_of_pos_right hi
    (by omega : 0 < k+1))]
  rfl

lemma second_sum (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) :
    |∑ i, second k h f i| ≤ 2 := by
  have he : 0+(k-1)*(2*h)<k^2 := by rw [← hp];have := width_square (k:=k) (by omega);omega
  have hh := paired safe (by omega) 0 h (by omega) he
  rw [zero_add,← hp,abs_le] at hh
  have hx : (∑ i ∈ range (k-1), second k h f i) = ap (k-1) f h (k+1) := by
    unfold ap
    apply sum_congr rfl
    intro i hi
    exact on_grid (mem_range.mp hi)
  have hy (i : ℕ) (hi : k-1 ≤ i) (hu : i<k+1) :
      second k h f i = pad k h f := by
    rw [second,maincol,val_cast i hu,extendWord,if_neg (not_lt.mpr (Nat.mul_le_mul_right _ hi))]
  have hr := sum_range_succ (fun i : ℕ => second k h f i) (k-1)
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at hr
  rw [← sum_range_cycle,sum_range_succ,hr,hx,hy _ le_rfl (by omega),hy k (by omega) (by omega),abs_le]
  unfold pad
  split <;> omega

lemma second_total (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) :
    ((k:ℤ)+1)^2-4 ≤ 2*amount (second k h f) univ := by
  have hs := mul_self_le_mul_self (abs_nonneg _) (second_sum safe hk hp)
  rw [← sq,sq_abs] at hs
  have hh := all_delta (second_binary safe.sign k h)
  rw [Nat.cast_add,Nat.cast_one] at hh
  unfold amount
  linarith only [hh,hs]

end Erdos176.Interlace
