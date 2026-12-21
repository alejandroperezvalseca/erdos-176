import Erdos176.Trim.Closer
import Erdos176.Interior.Shared

/-! The same strip contains all four positions of the second test. -/
namespace Erdos176.Diagonal
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

lemma in_strip (hk : 5 ≤ k) (hi : fringe k j i=0) (hv : fringe k j v=0)
    {t : ℕ} {l : Bool} (ht : valid l t) :
    ((j:ℤ)*(k+1) ≤ pos k i v (place k t l)) ∧
    pos k i v (place k t l) < ((k:ℤ)-1-j)*(k+1) := by
  have hui := middle hi
  have huv := middle hv
  rcases l with _|_
  · have h1 := mul_nonneg (show (0:ℤ) ≤ k+1-t by unfold valid at ht;omega)
      (show (0:ℤ) ≤ (v:ℤ)-j by omega)
    have h2 := mul_nonneg (show (0:ℤ) ≤ k+1-t by unfold valid at ht;omega)
      (show (0:ℤ) ≤ (k:ℤ)-2-j-v by omega)
    have h3 := mul_nonneg (show (0:ℤ) ≤ t by omega)
      (show (0:ℤ) ≤ (i:ℤ)-j by omega)
    have h4 := mul_nonneg (show (0:ℤ) ≤ t by omega)
      (show (0:ℤ) ≤ (k:ℤ)-2-j-i by omega)
    simp only [pos,place,Bool.false_eq_true,if_false]
    constructor <;> linarith only [h1,h2,h3,h4,Nat.cast_nonneg (α:=ℤ) k]
  have h0 : (t:ℤ) ≤ 3 := by have := ht.2.2 rfl;omega
  have h1 := mul_nonneg (show (0:ℤ) ≤ (i:ℤ)-j-3 by omega) (show (0:ℤ) ≤ k+1 by omega)
  have h2 := mul_nonneg (show (0:ℤ) ≤ (k:ℤ)-4-j-i by omega) (show (0:ℤ) ≤ k+1 by omega)
  have h3 := mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg (α:=ℤ) k)
  have h4 := mul_nonneg (Nat.cast_nonneg (α:=ℤ) t) (show (0:ℤ) ≤ (k:ℤ)+i-v by omega)
  have h5 := mul_nonneg (Nat.cast_nonneg (α:=ℤ) t) (show (0:ℤ) ≤ (k:ℤ)-i+v by omega)
  simp only [pos,place,if_true,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith only [h1,h2,h3,h4,h5]

lemma masked_role (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (S : Finset (ZMod (k+1)))
    (hk : 5 ≤ k) (hi : fringe k j i=0) (hv : fringe k j v=0)
    (t : ℕ) (l : ZMod (k+1) → Bool) (ht : ∀ d, valid (l d) t) :
    role k w (mask k j w f) S t l i v = role k w f S t l i v := by
  have hl := middle hi
  have he := in_strip hk hi hv (ht (Grid.diff k i v))
  have hh : (((k-1-j)*(k+1):ℕ):ℤ)=(k-1-j:ℤ)*(k+1) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : j ≤ k-1),Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast; rfl
  have hu : ((j*(k+1):ℕ):ℤ)=(j:ℤ)*(k+1) := by push_cast; rfl
  have ha : mask k j w f (pos k i v (place k t (l (Grid.diff k i v)))).toNat =
      f (pos k i v (place k t (l (Grid.diff k i v)))).toNat := by
    rw [mask,if_pos (by omega)]
  simp only [role,Cycle.cost,discrepancy,ha]

lemma shared_sites (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (S : Finset (ZMod (k+1)))
    (hk : 5 ≤ k) (hi : fringe k j i=0) (hv : fringe k j v=0) :
    sharedCost k w (mask k j w f) S i v = sharedCost k w f S i v := by
  have aux := masked_role w f S hk hi hv
  rw [sharedCost,aux 1 _ (by intro;simp [valid]),aux 2 _ (by intro;simp [valid]),
    aux 3 _ (by intro;unfold valid;omega),aux 4 _ (by intro;simp [valid])]
  rfl

end Erdos176.Diagonal
