import Erdos176.Cycle.Delta

/-! At most one sixth of all ordered pairs pass the cyclic sign conditions. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

def direction (x y s : ℤ) := if x=s then gap x y else 0

lemma direction_id {x y s : ℤ} (hx : sign x) (hy : sign y) (hs : sign s) :
    4*direction x y s = 2*gap x y + s*(x-y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hs with rfl|rfl <;> decide

def hit (w G : ZMod p → ℤ) (i j : ZMod p) :=
  if passes w (i-j) then direction (G i) (G j) (w (i-j)) else 0

lemma hit_nonneg (w G : ZMod p → ℤ) (i j : ZMod p) : 0 ≤ hit w G i j := by
  unfold hit direction
  split
  · split
    · exact (gap_bounds _ _).1
    · exact le_rfl
  · exact le_rfl

variable [NeZero p] {h : ℕ} {w G : ZMod p → ℤ}

lemma one_way (hg : binary G) (d : ZMod p) {s : ℤ} (hs : sign s) :
    2*(∑ i, direction (G i) (G (i-d)) s) = delta G d := by
  have he := sum_congr (s₁:=univ) rfl (fun i _ => direction_id (hg i) (hg (i-d)) hs)
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,sub_shift] at he
  unfold delta
  linarith

lemma hit_row (w G : ZMod p → ℤ) (i : ZMod p) :
    (∑ j, hit w G i j) = ∑ d ∈ goodSet w, direction (G i) (G (i-d)) (w d) := by
  unfold goodSet
  rw [sum_filter]
  apply Fintype.sum_equiv (Equiv.subLeft i)
  intro j
  simp [hit]

lemma hit_total (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G) :
    6*(∑ i, ∑ j, hit w G i j) ≤ (p:ℤ)^2 := by
  simp_rw [hit_row w G]
  rw [sum_comm]
  have he := sum_congr (s₁:=goodSet w) rfl (fun d _ => one_way hg d (hw d))
  rw [← mul_sum] at he
  linarith only [he,delta_total hp hw ha hg]

lemma partial_sum {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β)
    (F : α → β) (g : β → ℤ) (hf : Set.InjOn F (s : Set α)) (hm : ∀ i ∈ s, F i ∈ t)
    (hg : ∀ i, 0 ≤ g i) :
    (∑ i ∈ s, g (F i)) ≤ ∑ j ∈ t, g j := by
  rw [← sum_image hf]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hg i)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact hm i hi

lemma hit_limit (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G)
    (k : ℕ) (hk : k≤p) :
    6*(∑ i ∈ range k, ∑ j ∈ range k, hit w G i j) ≤ (p:ℤ)^2 := by
  have hi : Set.InjOn (fun i : ℕ => (i:ZMod p)) (range k : Set ℕ) := by
    intro i h1 j h2 he
    exact cast_inj_lt i j (lt_of_lt_of_le (mem_range.mp h1) hk)
      (lt_of_lt_of_le (mem_range.mp h2) hk) he
  have h1 := sum_le_sum (s:=range k) (fun i _ =>
    partial_sum (range k) univ (fun j : ℕ => (j:ZMod p)) (hit w G i) hi
      (fun _ _ => mem_univ _) (hit_nonneg _ _ _))
  have h2 := partial_sum (range k) univ (fun i : ℕ => (i:ZMod p)) (fun i => ∑ j, hit w G i j)
    hi (fun _ _ => mem_univ _) (fun _ => sum_nonneg (fun _ _ => hit_nonneg _ _ _ _))
  linarith only [h1,h2,hit_total hp hw ha hg]

end Erdos176.Cycle
