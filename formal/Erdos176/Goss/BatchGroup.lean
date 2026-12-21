import Erdos176.Goss.BatchEntry

/-! Compute the common prefixes and then add the columns in order.
A prefix reads only the columns already present before the batch. -/
namespace Erdos176.Goss.Pivots.Packed.Batch
open Finset
set_option maxHeartbeats 850000

variable {s floor : ℤ} {T U : Table} {A : Block} {j : ℕ}

lemma group_sound (hj : 4*j < 4294967296)
    (hp : ∀ l < j, (col T l).size = 4*(l+1)) (fuel i : ℕ)
    (hi : i+fuel = j) (a b c d : Row) (z : Columns)
    (ha : columnPrefix s A T j i a) (hb : columnPrefix s A T (j+1) i b)
    (hc : columnPrefix s A T (j+2) i c) (hd : columnPrefix s A T (j+3) i d)
    (h : group s.natAbs (Int64.ofInt s) A T j fuel i a b c d = some z) :
    columnPrefix s A T j j z.a ∧ columnPrefix s A T (j+1) j z.b ∧
    columnPrefix s A T (j+2) j z.c ∧ columnPrefix s A T (j+3) j z.d := by
  induction fuel generalizing i a b c d with
  | zero =>
    simp only [group,Option.some.injEq] at h
    subst z
    rw [Nat.add_zero] at hi
    subst i
    exact ⟨ha,hb,hc,hd⟩
  | succ fuel ih =>
    rw [group] at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨w,hw,x,hx,y,hy,u,hu,he⟩ := h
    have hl : 4*i < 4294967296 := by omega
    have hr : ∀ l ≤ i, (col T l).size=4*(l+1) := fun l hli => hp l (by omega)
    have hh := four_eq (col T i) a b c d i hl (by rw [hr i le_rfl];omega)
      ha.1.ge hb.1.ge hc.1.ge hd.1.ge
    exact ih (i+1) (by omega) w x y u
      (update_sound hl hr ha _ hh.1 hw)
      (update_sound hl hr hb _ hh.2.1 hx)
      (update_sound hl hr hc _ hh.2.2.1 hy)
      (update_sound hl hr hd _ hh.2.2.2 hu) he

lemma keep_prefix {r : ℕ} {a : Row} (h : ∀ l < j, col U l = col T l)
    (ha : columnPrefix s A T (j+r) j a) : columnPrefix s A U (j+r) j a := by
  refine ⟨ha.1,?_⟩
  intro i hi
  rw [h i hi]
  exact ha.2 i hi

lemma completed_push {m : ℕ} {z : Row} (hp : completeTo s floor A T m)
    (hr : ready s floor A T m z) : completeTo s floor A (T.push z) (m+1) := by
  refine ⟨by rw [Array.size_push,hp.1],?_⟩
  intro i hi
  rcases lt_or_eq_of_le (show i ≤ m by omega) with hi'|hi'
  · rw [col_push hp.1 hi']
    exact ready_push hp.1 hi'.le _ z (hp.2 i hi')
  subst i
  have hz : col (T.push z) m = z := by simp [col,← hp.1]
  rw [hz]
  exact ready_push hp.1 le_rfl _ z hr

lemma finish_sound {r : ℕ} {a : Row}
    (hj : 4*(j+r+1) < 4294967296) (hp : completeTo s floor A T (j+r))
    (ha : columnPrefix s A T (j+r) j a)
    (h : finish pivot floor s A T j r a = some U) :
    completeTo s floor A U (j+r+1) ∧ ∀ l < j, col U l = col T l := by
  unfold finish at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i x he
    have ht (i : ℕ) (hi : i < j+r) := (hp.2 i hi).1
    have hh := extend_sound (by omega) ht _ _ rfl _ _ ha.1 ha.2 he
    split at h
    · rename_i hz
      rw [Option.some.injEq] at h
      subst U
      refine ⟨completed_push hp ?_,fun l hl => col_push hp.1 (by omega) _⟩
      unfold ready
      dsimp only
      rw [inner_self_append _ _ (by omega) hh.1.ge,length_add,hh.1]
      exact ⟨by omega,budget_sound _ _ hz.2.2.2,hz.1,hz.2.1,hz.2.2.1,
        keep_rounds _ (by omega) hh.1 ht hh.2⟩
    · contradiction

end Erdos176.Goss.Pivots.Packed.Batch
