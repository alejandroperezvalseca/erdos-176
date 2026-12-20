import Erdos176.Quartic.Algebra

/-! The active slots are an interval. Their aggregate mixed derivative is nonnegative. -/
namespace Erdos176.Quartic
open Finset

set_option maxHeartbeats 900000

lemma eval_primitive (m : ℕ) (n q l p r a b d : ℚ)
    (hq : q = l+m+p+r) (hn : n = a+b+(q+m)*d) :
    5 * (∑ j ∈ range (m+1),
      mixed n q r (l+j) (a+((m:ℚ)-j)*d) (b+j*d)) =
      primitive l m p r a b d := by
  induction m generalizing p a with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at *
    rw [hn,hq]
    simp [primitive_zero]
  | succ m ih =>
    rw [sum_range_succ, mul_add]
    simp only [Nat.cast_succ] at hn hq ⊢
    rw [primitive_step, ← ih (p+1) (a+d) (by linarith) (by linarith)]
    congr 1
    · congr 1
      apply sum_congr rfl
      intro j _
      rw [show a+((m:ℚ)+1-j)*d = a+d+((m:ℚ)-j)*d by ring]
    · rw [hn, hq, sub_self, zero_mul, add_zero]

lemma edge_nonneg {m r p a b d : ℚ} (hm : 0 ≤ m) (hr : 1 ≤ r)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 < p → a ≤ d) :
    0 ≤ edge m r p a b d := by
  rcases hp.eq_or_lt with h|h
  · simp [edge, ← h]
  have hr' : 0 ≤ r := by linarith
  have hh := sub_nonneg.mpr (he h)
  unfold edge
  positivity

def clipped (F : ℚ → ℚ → ℚ) (a b : ℚ) : ℚ := if 0 < a ∧ 0 < b then F a b else 0

def group (h : ℕ) (F : ℚ → ℚ → ℚ → ℚ) (x y d : ℚ) :=
  ∑ i ∈ range (h+1), clipped (F i) (x-i*d) (y-((h:ℚ)-i)*d)

lemma group_mixed (h : ℕ) (n r x y d : ℚ)
    (hr : 1 ≤ r) (hd : 0 ≤ d) (hn : n = x+y+r*d) :
    0 ≤ group h (mixed n (h+r) r) x y d := by
  let s := (range (h+1)).filter (fun i : ℕ => 0 < x-i*d ∧ 0 < y-((h:ℚ)-i)*d)
  have mem (i : ℕ) : i ∈ s ↔ i ≤ h ∧ 0 < x-i*d ∧ 0 < y-((h:ℚ)-i)*d := by
    simp [s,Nat.lt_succ_iff]
  unfold group clipped
  rw [← sum_filter]
  change 0 ≤ ∑ i ∈ s, mixed n (h+r) r i (x-i*d) (y-((h:ℚ)-i)*d)
  by_cases hs : s.Nonempty
  · let l := s.min' hs
    let u := s.max' hs
    have hl := (mem l).mp (min'_mem _ _)
    have hu := (mem u).mp (max'_mem _ _)
    have hlu : l ≤ u := min'_le _ _ (max'_mem _ _)
    let m := u-l
    let p := h-u
    let a := x-u*d
    let b := y-((h:ℚ)-l)*d
    have el : l+m = u := by unfold m; omega
    have ep : u+p = h := by unfold p; omega
    have el' : (l:ℚ)+m = u := by exact_mod_cast el
    have ep' : (u:ℚ)+p = h := by exact_mod_cast ep
    have er (i : ℕ) : i ∈ s ↔ l ≤ i ∧ i ≤ u := by
      constructor
      · intro hi
        exact ⟨min'_le _ _ hi,le_max' _ _ hi⟩
      rintro ⟨hi,hj⟩
      apply (mem i).mpr
      have l1 : (l:ℚ) ≤ i := by exact_mod_cast hi
      have l2 : (i:ℚ) ≤ u := by exact_mod_cast hj
      refine ⟨by omega,?_,?_⟩
      · linarith only [hu.2.1, mul_le_mul_of_nonneg_right l2 hd]
      · linarith only [hl.2.2, mul_le_mul_of_nonneg_right l1 hd]
    have ha : 0 < (p:ℚ) → a ≤ d := by
      intro hp
      have hp' : 0 < p := by exact_mod_cast hp
      have hm : u+1 ∉ s := fun e => by have := (er _).mp e; omega
      by_contra! h
      apply hm
      apply (mem _).mpr
      unfold a at h
      push_cast
      exact ⟨by omega,by linarith, by linarith [hu.2.2]⟩
    have hb : 0 < (l:ℚ) → b ≤ d := by
      intro hp
      have hp' : 0 < l := by exact_mod_cast hp
      have hm : l-1 ∉ s := fun e => by have := (er _).mp e; omega
      by_contra! h
      apply hm
      apply (mem _).mpr
      unfold b at h
      rw [Nat.cast_sub hp', Nat.cast_one]
      exact ⟨by omega,by linarith [hl.2.1], by linarith⟩
    have he : (∑ j ∈ range (m+1),
        mixed n (h+r) r (l+j) (a+((m:ℚ)-j)*d) (b+j*d)) =
        ∑ i ∈ s, mixed n (h+r) r i (x-i*d) (y-((h:ℚ)-i)*d) := by
      refine sum_bij (fun j _ => l+j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [mem_range] at hj
        rw [er]
        dsimp only
        omega
      · intro j _ j' _ e
        exact Nat.add_left_cancel e
      · intro i hi
        rw [er] at hi
        refine ⟨i-l,mem_range.mpr (by omega),Nat.add_sub_of_le hi.1⟩
      · intro j _
        unfold a b
        rw [Nat.cast_add, ← el']
        congr 1 <;> ring
    rw [← he]
    apply nonneg_of_mul_nonneg_right _ (show (0:ℚ) < 5 by norm_num)
    rw [eval_primitive m n (h+r) l p r a b d (by linarith) (by
      unfold a b
      rw [← el']
      linarith)]
    have hr' : 0 ≤ r := by linarith
    have ha' : 0 ≤ a := hu.2.1.le
    have hb' : 0 ≤ b := hl.2.2.le
    have h1 := edge_nonneg (Nat.cast_nonneg m) hr (Nat.cast_nonneg p) hb' hd ha
    have h2 := edge_nonneg (Nat.cast_nonneg m) hr (Nat.cast_nonneg l) ha' hd hb
    have h3 := credit_nonneg (Nat.cast_nonneg l) (Nat.cast_nonneg m)
      (Nat.cast_nonneg p) hr ha' hb' hd
    unfold primitive
    positivity
  · simp [not_nonempty_iff_eq_empty.mp hs]

end Erdos176.Quartic
