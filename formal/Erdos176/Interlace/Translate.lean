import Erdos176.Interlace.Words

/-! Moving the origin changes the column residue by a and can omit its first site. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def translate (a : ℕ) (w : ZMod (k+1) → ℤ) (d : ZMod (k+1)) := w (d+a)

lemma translate_binary (hw : binary w) (a : ℕ) : binary (translate a w) := fun _ => hw _

lemma initial_translate (hw : anti w h) : initial (translate h w) = initial w := by
  ext d
  simp [initial,allowed,translate,hw _]

lemma doubles_translate (hw : anti w h) : doubles (translate h w) = doubles w := by
  rw [doubles,doubles,initial_translate hw]

lemma failing_translate (hw : anti w h) : oddFail (translate h w) = oddFail w := by
  ext d
  simp only [oddFail,mem_filter,doubles_translate hw]
  simp [passes,allowed,translate,hw _]

lemma discrep_translate (w : ZMod (k+1) → ℤ) (a x : ℕ) (g : ℕ → ℤ) :
    discrepancy (translate a w) (move a g) x = discrepancy w g (a+x) := by
  simp only [discrepancy,translate,move,Nat.cast_add,add_comm (a:ZMod (k+1))]

lemma miss_translate (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (d : ZMod (k+1))
    (j : ℕ) (ha : a ≤ k) :
    misses k (translate a w) (move a (mask k j w f)) d.val ≤
      misses k w (mask k j w f) (d+a).val := by
  let g := mask k j w f
  have he : d+a=((a+d.val:ℕ):ZMod (k+1)) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,add_comm d]
  unfold misses
  simp_rw [discrep_translate]
  by_cases hh : a+d.val < k+1
  · rw [he,val_cast _ hh]
    exact le_of_eq (sum_congr rfl fun c _ => by rw [← add_assoc,add_comm a,add_assoc])
  let b := a+d.val-(k+1)
  have hd := ZMod.val_lt d
  have hb : b < k+1 := by unfold b;omega
  have hn : a+d.val=b+(k+1) := by unfold b;omega
  have hp : (d+a).val=b := by
    rw [he,hn,Nat.cast_add,ZMod.natCast_self,add_zero,val_cast _ hb]
  let F (c : ℕ) := discrepancy w g (c*(k+1)+b)
  have hs : (∑ c ∈ range (k-1), F (c+1)) + F 0 =
      (∑ c ∈ range (k-1), F c) + F (k-1) := by
    rw [← sum_range_succ',← sum_range_succ]
  have hx : F (k-1) = 0 := by
    have hu := Nat.mul_le_mul_right (k+1) (show k-1-j ≤ k-1 by omega)
    simp only [F,g,discrepancy,mask,if_neg (by omega :
      ¬(j*(k+1) ≤ (k-1)*(k+1)+b ∧ (k-1)*(k+1)+b < (k-1-j)*(k+1))),gap,if_true]
  have hz : 0 ≤ F 0 := (gap_bounds _ _).1
  have hy (c : ℕ) : a+(c*(k+1)+d.val)=(c+1)*(k+1)+b := by
    rw [Nat.add_mul,one_mul];omega
  rw [hp]
  simp_rw [hy]
  change (∑ c ∈ range (k-1), F (c+1)) ≤ ∑ c ∈ range (k-1), F c
  omega

end Erdos176.Interlace
