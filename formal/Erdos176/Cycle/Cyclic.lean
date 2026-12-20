import Erdos176.Stability.Parameter
import Mathlib.Data.ZMod.Basic

/-! Signs and opposite pairs of residues on an even cycle. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

def sign (x : ℤ) := x=1 ∨ x= -1

def gap (x y : ℤ) : ℤ := if x=y then 0 else 1

lemma gap_bounds (x y : ℤ) : 0 ≤ gap x y ∧ gap x y ≤ 1 := by
  unfold gap
  split <;> omega

lemma gap_id {x y : ℤ} (hx : sign x) (hy : sign y) : 2*gap x y=1-x*y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

lemma gap_symm (x y : ℤ) : gap x y = gap y x := by
  by_cases h : x=y
  · simp [gap,h]
  · simp [gap,h,Ne.symm h]

lemma gap_triangle {x y z : ℤ} (hx : sign x) (hy : sign y) (hz : sign z) :
    gap x y + gap y z + gap x z ≤ 2 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> decide

def anti (w : ZMod p → ℤ) (h : ℕ) := ∀ d, w (d+(h:ZMod p)) = -w d

def binary (w : ZMod p → ℤ) := ∀ d, sign (w d)

lemma val_cast [NeZero p] (i : ℕ) (hi : i<p) : (i : ZMod p).val = i := by
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi]

lemma cast_inj_lt [NeZero p] (i j : ℕ) (hi : i<p) (hj : j<p)
    (he : (i:ZMod p)=j) : i=j := by
  have hh := congrArg ZMod.val he
  rwa [val_cast _ hi,val_cast _ hj] at hh

def step2 (d : ZMod p) := d+d

def allowed (w : ZMod p → ℤ) (d : ZMod p) := w d = w (step2 d)
def passes (w : ZMod p → ℤ) (d : ZMod p) := allowed w d ∧ allowed w (step2 d)

instance (w : ZMod p → ℤ) (d : ZMod p) : Decidable (allowed w d) := by
  unfold allowed; infer_instance

instance (w : ZMod p → ℤ) (d : ZMod p) : Decidable (passes w d) := by
  unfold passes; infer_instance

lemma double_h (h : ℕ) (hp : p=2*h) : (h:ZMod p)+h=0 := by
  have he : h+h=p := by omega
  rw [← Nat.cast_add,he,ZMod.natCast_self]

lemma opp_iff {w : ZMod p → ℤ} {h : ℕ} (hw : binary w) (ha : anti w h)
    (hp : p=2*h) (d : ZMod p) :
    allowed w (d+(h:ZMod p)) ↔ ¬ allowed w d := by
  have he : step2 (d+(h:ZMod p))=step2 d := by
    unfold step2
    rw [add_add_add_comm,double_h h hp,add_zero]
  unfold allowed
  rw [he,ha d]
  rcases hw d with hd|hd <;> rcases hw (step2 d) with he|he <;> omega

end Erdos176.Cycle
