import Erdos176.Smooth.Extend

/-! A triangular bound on how many exterior positions a centered probe can miss. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def edgeLength (k j : ℕ) : ℕ := k-(j+1)^2
def endCost (r : ℕ) (b x : ℤ) := max 0 ((r:ℤ)-(x-b))
def reflect (k : ℕ) (x : ℤ) := (k:ℤ)^2-2-x
def early (k j : ℕ) (x : ℤ) :=
  (used k x).filter (fun d => core k 0 (x-((j:ℤ)+1)*d))
def misses (k j : ℕ) (x : ℤ) := used k x \ early k j x

lemma tri_sum (r : ℕ) : 2*(∑ i ∈ range r, ((r:ℤ)-i))=r*((r:ℤ)+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ']
    simp only [Nat.cast_succ,Nat.cast_zero,sub_zero,add_sub_add_right_eq_sub]
    linarith only [ih]

lemma tri (S : Finset ℤ) (r : ℕ) {b : ℤ} {F : ℤ → ℤ}
    (hi : Set.InjOn F ↑S) (hs : ∀ x ∈ S, b ≤ F x) :
    2*(∑ x ∈ S, endCost r b (F x)) ≤ r*((r:ℤ)+1) := by
  let T := S.filter (fun x => F x-b < r)
  let a (x : ℤ) := (F x-b).toNat
  have he : T.image a ⊆ range r := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have := (mem_filter.mp hx).2
    have := hs x (mem_filter.mp hx).1
    exact mem_range.mpr (by unfold a;omega)
  have hj : Set.InjOn a ↑T := by
    intro x hx y hy h
    have h1 := (mem_filter.mp hx).1
    have h2 := (mem_filter.mp hy).1
    unfold a at h
    exact hi h1 h2 (by have := hs x h1;have := hs y h2;omega)
  have ht := sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => (r:ℤ)-i) he
    (fun i h _ => by dsimp only;have := mem_range.mp h;omega)
  rw [sum_image hj] at ht
  have hc : (∑ x ∈ S, endCost r b (F x)) = (∑ x ∈ T, ((r:ℤ)-a x)) := by
    rw [show T=S.filter (fun x => F x-b < r) by rfl,sum_filter]
    refine sum_congr rfl fun x hx => ?_
    have := hs _ hx
    unfold a endCost
    split_ifs <;> omega
  rw [hc,← tri_sum]
  exact mul_le_mul_of_nonneg_left ht (by decide)

lemma step_bounds (hk : 1 ≤ k) (hx : core k j x) (hd : d ∈ used k x) :
    -(k:ℤ)+j < d ∧ d < (k:ℤ)-j := by
  have hn := ((mem_used hk).mp hd).2
  have hh : (0:ℤ)<k := by omega
  constructor <;> apply lt_of_mul_lt_mul_left _ hh.le <;>
    linarith only [hx.1,hx.2,hn.1,hn.2,hh,show (0:ℤ) ≤ j by omega]

lemma one_side (j : ℕ)
    {z : ℤ} {g : ℤ → ℤ} (hg : Function.Injective g)
    (hu : ∀ d ∈ used k x, g d < (k:ℤ)-j) :
    ((j:ℤ)+1)*(((used k x).filter (fun d => z < ((j:ℤ)+1)*g d)).card:ℤ) ≤
      endCost (edgeLength k j) ((j:ℤ)*(k+1)) z := by
  let S := (used k x).filter (fun d => z < ((j:ℤ)+1)*g d)
  let U := S.image g
  have hp : (0:ℤ) ≤ j+1 := by omega
  have hr : (k:ℤ)-((j:ℤ)+1)^2 ≤ (edgeLength k j:ℤ) := by
    have ht : (((j+1)^2:ℕ):ℤ)=((j:ℤ)+1)^2 := by push_cast;rfl
    unfold edgeLength
    omega
  change _*(S.card:ℤ) ≤ _
  by_cases hn : U.Nonempty
  case neg =>
    have he : U.card=S.card := card_image_of_injOn hg.injOn
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at he
    rw [← he,Nat.cast_zero,mul_zero]
    exact le_max_left _ _
  let a := U.min' hn
  have ha : a ∈ U := min'_mem U hn
  have hh (t : ℤ) (ht : t ∈ U) : z < ((j:ℤ)+1)*t ∧ t < (k:ℤ)-j := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
    exact ⟨(mem_filter.mp hd).2,hu _ (mem_filter.mp hd).1⟩
  have hs : U ⊆ Ico a ((k:ℤ)-j) := fun t ht =>
    mem_Ico.mpr ⟨min'_le _ _ ht,(hh _ ht).2⟩
  have hc := card_le_card hs
  rw [Int.card_Ico,show U.card=S.card from card_image_of_injOn hg.injOn] at hc
  have hm := hh a ha
  have he : (S.card:ℤ) ≤ (k:ℤ)-j-a := by omega
  apply le_trans _ (le_max_right _ _)
  have ht : z+1 ≤ ((j:ℤ)+1)*a := by omega
  linarith only [hr,ht,mul_le_mul_of_nonneg_left he hp]

end Erdos176.Smooth
