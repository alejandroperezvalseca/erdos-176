import Erdos176.Interlace.Window

/-! If a corner is exceptional, at most one order can give a wrong window. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def fault (a b y r : ℤ) := if a ≠ b ∧ r+a-y ≠ a then (4:ℤ) else 0

lemma fault_pair (u v y z r : ℤ)
    (hu : sign u) (hv : sign v) (hy : sign y) (hz : sign z) (hr : sign r)
    (h1 : |r+u-y| ≤ 1) (h2 : |r+v-z| ≤ 1) :
    fault u v y r+fault v u z r ≤ (u-v)*(y-z) := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
    rcases hr with rfl|rfl <;> norm_num [fault] at *

def badWay (k : ℕ) (g : ℕ → ℤ) (i v : ℕ) :=
  if Grid.diagonal k g i ≠ Grid.diagonal k g v ∧
    ap k (Cycle.path k g i v) 2 1 ≠ Grid.diagonal k g i then (4:ℤ) else 0

lemma badWay_eq (k : ℕ) (g : ℕ → ℤ) (i v : ℕ) :
    badWay k g i v = fault (Grid.diagonal k g i) (Grid.diagonal k g v)
      (corner k g i v) (ap k (Cycle.path k g i v) 1 1) := by
  have hh := Period.step_move k 1 1 (Cycle.path k g i v)
  rw [mul_one,add_comm 1 k,path_end,corner_first,show (1:ℕ)+1=2 by decide] at hh
  have he : ap k (Cycle.path k g i v) 2 1 =
      ap k (Cycle.path k g i v) 1 1 + Grid.diagonal k g i - corner k g i v := by
    unfold Grid.diagonal;omega
  rw [badWay,fault,he]

lemma badWays (safe : Safe (k^2) k f) (ho : k%2=1) (hf : Fits k a L)
    (hi : i<L) (hv : v<L) :
    badWay k (move a f) i v + badWay k (move a f) v i ≤ turn k (move a f) i v := by
  by_cases hn : i=v
  · subst v
    simp [badWay,turn]
  have hw (b c : ℕ) (hb : b<L) (hc : c<L) (hne : b≠c) :
      |ap k (Cycle.path k (move a f) b c) 1 1 + Grid.diagonal k (move a f) b -
        corner k (move a f) b c| ≤ 1 := by
    have hh := Period.step_move k 1 1 (Cycle.path k (move a f) b c)
    rw [mul_one,add_comm 1 k,path_end,corner_first,show (1:ℕ)+1=2 by decide] at hh
    have hs := second_window safe hf hb hc hne
    rw [abs_le] at hs ⊢
    unfold Grid.diagonal
    omega
  have hr : sign (ap k (Cycle.path k (move a f) i v) 1 1) := by
    have hh := abs_le.mp (shifted_ap (t:=1) safe hn
      (middle_position hf hi hv (by omega)) (middle_position hf hi hv (by omega)))
    have he : Period.Signs (Cycle.path k (move a f) i v) := fun _ => safe.sign _
    have hx := Period.sum_parity he k 1 1
    unfold sign
    omega
  have h2 := hw v i hv hi (Ne.symm hn)
  rw [← sum_symmetric k (move a f) i v] at h2
  rw [badWay_eq,badWay_eq,← sum_symmetric k (move a f) i v]
  exact fault_pair _ _ _ _ _ (safe.sign _) (safe.sign _) (safe.sign _) (safe.sign _)
    hr (hw i v hi hv hn) h2

end Erdos176.Interlace
