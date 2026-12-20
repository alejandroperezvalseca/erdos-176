import Erdos176.Grid.Compact

/-! Truncate the number of cyclic changes before charging them to individual columns. -/
namespace Erdos176.Cap
open Finset Four Stability Cycle Grid
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable [NeZero p]

def amount (G : ZMod p → ℤ) (S : Finset (ZMod p)) := ∑ d ∈ S, delta G d

def limited (G : ZMod p → ℤ) (d : ZMod p) := min (2*delta G d) (p:ℤ)

def volume (G : ZMod p → ℤ) (S : Finset (ZMod p)) := ∑ d ∈ S, limited G d

variable {h : ℕ} {w G : ZMod p → ℤ} {S : Finset (ZMod p)}

def doubles (w : ZMod p → ℤ) := (initial w).image step2

lemma count_initial (hp : p=2*h) (hw : binary w) (ha : anti w h) :
    (initial w).card = h := by
  have he : (initial w).card+(firstSet w).card=p := by
    simpa [initial,firstSet,ZMod.card] using
      card_filter_add_card_filter_not (s:=univ) (p:=fun d => ¬allowed w d)
  have := first_size hp hw ha
  omega

lemma inj_initial (hp : p=2*h) (hw : binary w) (ha : anti w h) :
    Set.InjOn step2 (initial w : Set (ZMod p)) := by
  rw [← times_two p]
  exact double_injective hp (initial_sep hp hw ha)

lemma count_doubles (hp : p=2*h) (hw : binary w) (ha : anti w h) :
    (doubles w).card=h := by
  rw [doubles,card_image_of_injOn (inj_initial hp hw ha),count_initial hp hw ha]

lemma in_doubles (hp : p=2*h) (hw : binary w) (ha : anti w h) (d : ZMod p) :
    step2 d ∈ doubles w := by
  by_cases hb : allowed w d
  · have hh : step2 (d+(h:ZMod p))=step2 d := by
      unfold step2
      rw [add_add_add_comm,double_h h hp,add_zero]
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,fun hd => (opp_iff hw ha hp d).mp hd hb⟩,hh⟩
  · exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩

lemma cover_double (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G) :
    amount G (doubles w) ≤ volume G (initial w) := by
  unfold amount doubles volume
  rw [sum_image (inj_initial hp hw ha)]
  refine sum_le_sum (fun d _ => le_min ?_ (delta_bounds _ _).2)
  unfold step2
  linarith only [(compare_delta hg d d).1]

lemma half_split (hp : p=2*h) (hs : separate S h) (hn : S.card=h) (F : ZMod p → ℤ) :
    (∑ d ∈ S, F d)+(∑ d ∈ S, F (d+(h:ZMod p)))=∑ d, F d := by
  let a := (h:ZMod p)
  have hi : Set.InjOn (fun d => d+a) (S : Set (ZMod p)) := by
    intro x _ y _ he
    exact add_right_cancel he
  have hd : Disjoint S (S.image (fun d => d+a)) := by
    rw [disjoint_left]
    intro x hx hh
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
    exact hs y hy hx
  have hu : S ∪ S.image (fun d => d+a) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,card_union_of_disjoint hd,card_image_of_injOn hi,hn,ZMod.card]
    omega
  rw [← hu,sum_union hd,sum_image hi]


end Erdos176.Cap
