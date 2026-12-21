import Erdos176.Interlace.Margin
import Erdos176.Interlace.Read

/-! Charge a selected crossing to an observed site, a wrong window, or an end index. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def agrees (L : ℕ) (g : ℕ → ℤ) (G : ZMod (k+1) → ℤ) :=
  ∀ i<L, G i=Grid.diagonal k g i

lemma saved (hw : binary w) (hg : binary G) (d : ZMod (k+1))
    (he : Grid.diff k i v=d) (ha : G i=w d) (hb : G i ≠ G v) :
    endCost L t j w G d i v = 2*(edge L t i+edge L j v) := by
  rw [endCost,if_pos he,if_pos he,leftCost,rightCost,ha]
  rcases hw d with hd|hd <;> rcases hg v with hv|hv <;>
    rw [hd,hv] <;> first | ring1 | omega

lemma record (hw : binary w) (hg : binary G) {g : ℕ → ℤ} (hm : agrees L g G)
    (ht : 3 ≤ t) (hl : L ≤ k) (c : ℤ) (hc : 0 ≤ c)
    (hf : active k i v → i+t<L → v<L → edge L t i=0 → edge L j v=0 →
      ap k (Cycle.path k g i v) 2 1 = w (Grid.diff k i v) → Grid.diff k i v=d → 1 ≤ c) :
    4*failed w G {d} i v ≤ 4*c+penalty k L g d i v + 2*endCost L t j w G d i v := by
  have hn := end_ge hw hg d L t j i v
  have hz := penalty_ge g L i v d
  simp only [failed,mem_singleton,crosses,direction,gap]
  by_cases he : (i:ZMod (k+1))-v=d
  case neg => rw [if_neg he];omega
  rw [if_pos he,he]
  by_cases ha : G i = w d
  case neg => rw [if_neg ha];omega
  rw [if_pos ha]
  by_cases hb : G i = G v
  · rw [if_pos hb];omega
  rw [if_neg hb,saved hw hg d he ha hb]
  have hu := edge_ge L t i
  have hu' := edge_ge L j v
  by_cases h : edge L t i=0 ∧ edge L j v=0
  case neg => omega
  obtain ⟨hit,hil⟩ := interior h.1
  obtain ⟨_,hvl⟩ := interior h.2
  have hv : v<L := by omega
  have hi : i<L := by omega
  have hi' := hm i hi
  have hv' := hm v hv
  have hne : i≠v := fun eq => hb (by rw [eq])
  have hd : active k i v := ⟨by unfold deep;omega,hne⟩
  rw [penalty,if_pos (show Grid.diff k i v = d from he),faultAt,if_pos hi,if_pos hv,badWay]
  rw [hi',hv'] at hb
  by_cases hx : ap k (Cycle.path k g i v) 2 1 = Grid.diagonal k g i
  · have hs : ap k (Cycle.path k g i v) 2 1 = w (Grid.diff k i v) := by
      exact hx.trans (hi'.symm.trans (ha.trans (congrArg w he.symm)))
    have hh := hf hd hil hv h.1 h.2 hs he
    split <;> omega
  rw [if_pos ⟨hb,hx⟩]
  omega

lemma account (hw : binary w) (hg : binary G) {g : ℕ → ℤ} (hm : agrees L g G)
    (ht : 3 ≤ t) (hl : L ≤ k) (c : ℕ → ℕ → ℤ) (hc : ∀ i v, 0 ≤ c i v)
    (hf : ∀ i v, active k i v → i+t<L → v<L → edge L t i=0 → edge L j v=0 →
      ap k (Cycle.path k g i v) 2 1 = w (Grid.diff k i v) → Grid.diff k i v=d → 1 ≤ c i v) :
    2*delta G d ≤ 4*(∑ i ∈ range k, ∑ v ∈ range k, c i v) +
      totalFee k L g d + 2*discarded L t j w G d + 4 := by
  have he := sum_le_sum (s:=range k) fun i _ => sum_le_sum (s:=range k) fun v _ =>
    record hw hg hm ht hl _ (hc i v) (hf i v)
  simp only [sum_add_distrib,← mul_sum] at he
  have hh := omitted d hw hg
  unfold Grid.square at hh
  unfold totalFee
  linarith only [he,hh,sum_end hw hg d L t j]

end Erdos176.Interlace
