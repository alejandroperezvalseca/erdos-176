import Erdos176.Linear.Row

/-! Finite sums over columns, injections and a majority estimate for arbitrary sets of signs. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

lemma image_bound {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β)
    (u : α → β) (F : β → ℤ) (hf : ∀ b, 0 ≤ F b)
    (hi : Set.InjOn u S) (ht : ∀ a ∈ S, F (u a) ≠ 0 → u a ∈ T) :
    (∑ a ∈ S, F (u a)) ≤ ∑ b ∈ T, F b := by
  let V := S.filter fun a => F (u a) ≠ 0
  have he : (∑ a ∈ V, F (u a)) = ∑ a ∈ S, F (u a) := by
    refine sum_subset (filter_subset _ _) fun a ha h => ?_
    exact Classical.byContradiction fun hn => h (mem_filter.mpr ⟨ha,hn⟩)
  have hc : V.image u ⊆ T := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact ht a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  rw [← he,← sum_image (hi.mono (show (V:Set α) ⊆ S from filter_subset _ _))]
  exact sum_le_sum_of_subset_of_nonneg hc fun b _ _ => hf b

lemma column_sums (k p : ℕ) (F : ℕ → ℤ) :
    (∑ b ∈ range p, ∑ i ∈ range k, F (b+i*p)) =
    ∑ x ∈ range (k*p), F x := by
  rw [sum_comm,blocks]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg F (add_comm _ _)

lemma cast_plus (k b i : ℕ) : ((b+i*(k+1):ℕ):ZMod k) = b+(i:ZMod k) := by
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,Nat.cast_one,zero_add,mul_one]

lemma cast_col (p b i : ℕ) : ((b+i*p:ℕ):ZMod p) = b := by
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero]

lemma shift_sum [NeZero p] (F : ZMod p → ℤ) (b : ZMod p) :
    (∑ i, F (b+i)) = ∑ i, F i :=
  Fintype.sum_equiv (Equiv.addLeft b) _ _ (by intro i;rfl)

lemma all_classes [NeZero k] (F : ZMod k → ℤ) (b : ℕ) :
    (∑ i ∈ range k, F ((b+i*(k+1):ℕ):ZMod k)) = ∑ x, F x := by
  simp only [cast_plus]
  rw [Grid.sum_range_cycle (fun i : ZMod k => F ((b:ZMod k)+i)),shift_sum]

def indexSet (R : Finset (ZMod k)) (b : ℕ) :=
  (range k).filter (fun i => ((b+i*(k+1):ℕ):ZMod k) ∈ R)

lemma index_size [NeZero k] (R : Finset (ZMod k)) (b : ℕ) :
    (indexSet R b).card=R.card := by
  have he := all_classes (k:=k) (fun u => if u ∈ R then (1:ℤ) else 0) b
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter] at he
  exact_mod_cast he

lemma gap_abs {x y : ℤ} (hx : sign x) (hy : sign y) : |x-y|=2*gap x y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

lemma vote_sign (x : ℤ) : sign (vote x) := by
  unfold vote sign
  split <;> simp

lemma vote_id (x : ℤ) : x * vote x = |x| := by
  unfold vote
  split
  next h => rw [mul_one,abs_of_nonneg h]
  next h => rw [mul_neg,mul_one,abs_of_nonpos (by omega)]

lemma votes (S : Finset ℕ) (u : ℕ → ℤ) (hu : Period.Signs u) :
    2*(∑ i ∈ S, gap (u i) (vote (∑ j ∈ S, u j))) = (S.card:ℤ)-|∑ i ∈ S, u i| := by
  simp only [mul_sum,gap_id (hu _) (vote_sign _),sum_sub_distrib,sum_const,nsmul_eq_mul,
    mul_one,← sum_mul,vote_id]

lemma pair_cost (S : Finset ℕ) (u : ℕ → ℤ) (hu : Period.Signs u) :
    (S.card:ℤ)*(∑ i ∈ S, gap (u i) (vote (∑ j ∈ S, u j))) ≤
      ∑ i ∈ S, ∑ j ∈ S, if i<j then 2*gap (u i) (u j) else 0 := by
  let P (i j : ℕ) := if i<j then 2*gap (u i) (u j) else 0
  have he (i j : ℕ) : P i j + P j i = 1-u i*u j := by
    rcases lt_trichotomy i j with h|h|h
    · simp only [P,if_pos h,if_neg (not_lt.mpr h.le),add_zero,gap_id (hu _) (hu _)]
    · subst j
      simp only [P,lt_self_iff_false,if_false,zero_add]
      rcases hu i with hh|hh <;> rw [hh] <;> decide
    simp only [P,if_pos h,if_neg (not_lt.mpr h.le),zero_add,gap_id (hu _) (hu _),mul_comm]
  have hx : 2*(∑ i ∈ S, ∑ j ∈ S, P i j) = (S.card:ℤ)^2-(∑ i ∈ S, u i)^2 := by
    rw [two_mul]
    conv => lhs;rhs;rw [sum_comm]
    simp only [← sum_add_distrib,he]
    simp only [sum_sub_distrib,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul,mul_one,sq]
  have hb : |∑ i ∈ S, u i| ≤ (S.card:ℤ) := by
    simpa only [sign_abs hu,sum_const,nsmul_eq_mul,mul_one] using abs_sum_le_sum_abs u S
  have ht := mul_le_mul_of_nonneg_left hb (abs_nonneg (∑ i ∈ S, u i))
  rw [← sq,sq_abs] at ht
  change _ ≤ ∑ i ∈ S, ∑ j ∈ S, P i j
  linarith only [hx,ht,congrArg (fun x => (S.card:ℤ)*x) (votes S u hu)]

end Erdos176.Linear
