import Erdos176.Interior.Volume

/-!
For a fixed step, the omitted diagonal index k can serve as only one
end of a counted pair. The sign of G at that index fixes its role.
-/
namespace Erdos176.Trim
open Finset Four Stability Cycle Grid Cap Center Interior
variable {k h i j v : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
set_option maxHeartbeats 850000

lemma omitted (d : ZMod (k+1)) (hw : binary w) (hg : binary G) :
    delta G d ≤ 2*Grid.square k (failed w G {d})+2 := by
  have he := complete_count hw hg {d}
  have hh : failed w G {d} k k = 0 := by simp [failed,crosses,direction,gap]
  rw [amount,sum_singleton,cycle_square,hh] at he
  have hi : (∑ i ∈ range k, if (i:ZMod (k+1))-k=d then (1:ℤ) else 0) ≤ 1 := by
    refine one_index (k:=k) (c:=1) (F:=fun a : ℕ => (a:ZMod (k+1))-(k:ZMod (k+1))) d (by decide) ?_
    intro a ha b hb hab
    exact cast_inj_lt (p:=k+1) a b (by omega) (by omega) (sub_left_inj.mp hab)
  have hv : (∑ v ∈ range k, if (k:ZMod (k+1))-v=d then (1:ℤ) else 0) ≤ 1 := by
    refine one_index (k:=k) (c:=1) (F:=fun a : ℕ => (k:ZMod (k+1))-(a:ZMod (k+1))) d (by decide) ?_
    intro a ha b hb hab
    exact cast_inj_lt (p:=k+1) a b (by omega) (by omega) (sub_right_inj.mp hab)
  by_cases hs : G k = w d
  · have h0 (a : ZMod (k+1)) : failed w G {d} a k = 0 := by
      unfold failed crosses direction
      simp only [mem_singleton]
      split_ifs with h h'
      · rw [h] at h'
        exact if_pos (h'.trans hs.symm)
      all_goals rfl
    have hu (v : ℕ) (_ : v ∈ range k) :
        failed w G {d} k v ≤ if (k:ZMod (k+1))-v=d then 1 else 0 := by
      simp only [failed,crosses,direction,mem_singleton,gap]
      split_ifs <;> omega
    simp only [h0,sum_const_zero] at he
    linarith only [he,(sum_le_sum hu).trans hv]
  · have h0 (a : ZMod (k+1)) : failed w G {d} k a = 0 := by
      simp only [failed,crosses,direction,mem_singleton]
      split_ifs with h h'
      · rw [h] at h'
        contradiction
      all_goals rfl
    have hu (i : ℕ) (_ : i ∈ range k) :
        failed w G {d} i k ≤ if (i:ZMod (k+1))-k=d then 1 else 0 := by
      simp only [failed,crosses,direction,mem_singleton,gap]
      split_ifs <;> omega
    simp only [h0,sum_const_zero] at he
    linarith only [he,(sum_le_sum hu).trans hi]

lemma first_omitted (safe : Safe (k^2) k f) (hw : binary w) (d : ZMod (k+1)) :
    2*delta (maincol k f) d - 4*countStep k w f d ≤ 4 := by
  have he := omitted d hw (show binary (maincol k f) from fun _ => safe.sign _)
  unfold countStep;omega

end Erdos176.Trim
