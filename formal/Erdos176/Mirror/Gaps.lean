import Erdos176.Center.Lift

/-! A bound for the extra steps at the far end of a directed progression. -/
namespace Erdos176.Mirror
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 850000

lemma span_bound {s : Finset ℤ}
    (h : ∀ a ∈ s, ∀ b ∈ s, b-a < (r:ℤ)) : s.card ≤ r := by
  by_cases hs : s.Nonempty
  · have hh := h _ (min'_mem _ hs) _ (max'_mem _ hs)
    have hc : s ⊆ Icc (s.min' hs) (s.max' hs) :=
      fun _ hu => mem_Icc.mpr ⟨min'_le _ _ hu,le_max' _ _ hu⟩
    have := card_le_card hc
    rw [Int.card_Icc] at this
    omega
  · simp [not_nonempty_iff_eq_empty.mp hs]

def broad (k i : ℕ) (x : ℤ) := (Ioo (-(k:ℤ)) k).filter
    (fun d => 0 ≤ x+((k:ℤ)-i)*d ∧ x+((k:ℤ)-i)*d < (k:ℤ)^2)

def extras (k i : ℕ) (x : ℤ) := broad k i x \ steps k x

lemma card_broad (hi : i < k) (hr : k^2 ≤ (k-i)*(k+r)) (x : ℤ) :
    (broad k i x).card ≤ k+r := by
  apply span_bound
  intro a ha b hb
  have ha' := (mem_filter.mp ha).2.1
  have hb' := (mem_filter.mp hb).2.2
  have hr' : (k:ℤ)^2 ≤ ((k:ℤ)-i)*(k+r) := by
    rw [← Nat.cast_sub hi.le]
    exact_mod_cast hr
  by_contra! h
  have hl := mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ k-(i:ℤ) by omega)
  push_cast at hl
  linarith only [ha',hb',hr',hl]

lemma card_extras (hk : 1 ≤ k) (hx : inside k x) (hi : i < k)
    (hr : k^2 ≤ (k-i)*(k+r)) : (extras k i x).card ≤ r := by
  have hs : steps k x ⊆ broad k i x := by
    intro d hd
    have hh := (mem_steps hk).mp hd
    exact mem_filter.mpr ⟨mem_Ioo.mpr (extent hk hx hh),
      between hx hh (by omega : (0:ℤ) ≤ k-(i:ℤ)) (by omega)⟩
  have hv := card_broad hi hr x
  rw [extras,card_sdiff_of_subset hs,steps,card_image_of_injOn (step_inj k x),card_range]
  omega

lemma ray_extra (hk : 1 ≤ k) (hx : core k i x) (hd : d ∈ extras k i x) :
    ray i x d ∈ field k := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hd
  have hn : d ≠ 0 := by
    rintro rfl
    exact h' (zero_step hk (core_in hx))
  obtain ⟨hr,hh⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hr
  have h1 := mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg (α:=ℤ) i)
  have h2 := mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α:=ℤ) i)
  rw [mem_field hk,mem_used hk]
  change inside k (x-i*d) ∧ d ≠ 0 ∧ inside k (x-i*d+k*d)
  refine ⟨⟨?_,?_⟩,hn,?_⟩
  · linarith only [hx.1,h1,Nat.cast_nonneg (α:=ℤ) i]
  · linarith only [hx.2,h2,Nat.cast_nonneg (α:=ℤ) i]
  · rw [show x-i*d+k*d=x+((k:ℤ)-i)*d by ring]
    exact hh

lemma mem_extra {P : ℤ × ℤ} (hP : P ∈ field k)
    (hd : P.2 ∉ steps k (idx i P)) : P.2 ∈ extras k i (idx i P) := by
  obtain ⟨h,h'⟩ := mem_filter.mp hP
  apply mem_sdiff.mpr
  refine ⟨mem_filter.mpr ⟨(mem_product.mp h).2,?_⟩,hd⟩
  rw [show idx i P+((k:ℤ)-i)*P.2=P.1+k*P.2 by unfold idx;ring]
  exact h'.2

end Erdos176.Mirror
