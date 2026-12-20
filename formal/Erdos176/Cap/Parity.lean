import Erdos176.Cap.Mass

/-! For an odd half-period, every pair contains a unique even residue. -/
namespace Erdos176.Cap
open Finset Four Stability Cycle Grid
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable [NeZero p] {h : ℕ} {w G : ZMod p → ℤ}

def evenFirst (w : ZMod p → ℤ) := (doubles w).filter (allowed w)
def outside (w : ZMod p → ℤ) := (doubles w).filter (fun d => ¬allowed w d)

lemma odd_even_split (hp : p=2*h) (hw : binary w) (ha : anti w h) (hh : h%2=1)
    (H : ZMod p → ℤ) :
    (∑ d ∈ doubles w, H d)+(∑ d ∈ doubles w, H (d+(h:ZMod p)))=∑ d, H d := by
  apply half_split hp _ (count_doubles hp hw ha)
  unfold doubles
  rw [← times_two]
  exact even_sep hp hh _ 2 (Or.inl rfl)

lemma even_translation (hp : p=2*h) (hw : binary w) (ha : anti w h)
    {d : ZMod p} (hd : d ∈ doubles w) (H : ZMod p → ℤ) :
    (∑ t ∈ doubles w, H (t+d)) = ∑ t ∈ doubles w, H t := by
  have hi : Set.InjOn (fun t => t+d) (doubles w : Set (ZMod p)) := by
    intro x _ y _ he
    exact add_right_cancel he
  have hs : (doubles w).image (fun t => t+d) = doubles w := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hd
      rw [show step2 u+step2 v=step2 (u+v) by unfold step2;ring]
      exact in_doubles hp hw ha _
    · rw [card_image_of_injOn hi]
  rw [← sum_image hi,hs]

lemma parity_bounds (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G)
    (hh : h%2=1) {d : ZMod p} (hd : d ∈ doubles w) :
    (p:ℤ)*delta G d ≤ 4*amount G (doubles w) ∧
    2*amount G univ-4*amount G (doubles w) ≤ (p:ℤ)*delta G (d+(h:ZMod p)) := by
  have he : (p:ℤ)=2*h := by exact_mod_cast hp
  have hx := sum_le_sum (s:=doubles w) (fun t _ => (compare_delta hg t d).2.2.1)
  have hy := sum_le_sum (s:=doubles w)
    (fun t _ => (compare_delta hg t (d+(h:ZMod p))).1)
  have ht := even_translation hp hw ha hd (fun t => delta G (t+(h:ZMod p)))
  simp only [← add_assoc] at hy
  rw [sum_const,nsmul_eq_mul,count_doubles hp hw ha,sum_add_distrib,
    even_translation hp hw ha hd] at hx
  rw [sum_const,nsmul_eq_mul,count_doubles hp hw ha,sum_sub_distrib,ht] at hy
  unfold amount
  rw [he]
  constructor <;> linarith only [hx,hy,odd_even_split hp hw ha hh (delta G)]

lemma initial_decomp (hp : p=2*h) (hw : binary w) (ha : anti w h) (hh : h%2=1)
    (H : ZMod p → ℤ) :
    (∑ d ∈ initial w, H d)=
    (∑ d ∈ outside w, H d)+(∑ d ∈ evenFirst w, H (d+(h:ZMod p))) := by
  rw [initial,sum_filter,outside,evenFirst,sum_filter,sum_filter,
    ← odd_even_split hp hw ha hh]
  simp [opp_iff hw ha hp]

lemma even_decomp (w G : ZMod p → ℤ) :
    amount G (doubles w)=amount G (evenFirst w)+amount G (outside w) := by
  unfold amount evenFirst outside
  exact (sum_filter_add_sum_filter_not _ _ _).symm

lemma three_sets (w G : ZMod p → ℤ) :
    amount G univ=amount G (initial w)+amount G (later w)+amount G (goodSet w) := by
  simp only [amount,initial,later,goodSet,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  by_cases hx : allowed w d <;> by_cases hy : allowed w (step2 d) <;> simp [hx,hy,passes]

lemma double_even_first (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G) :
    2*amount G (goodSet w)+amount G (evenFirst w) ≤ 2*(p:ℤ)*(evenFirst w).card := by
  have hs : ∀ d ∈ goodSet w, step2 d ∈ evenFirst w := fun d hd =>
    mem_filter.mpr ⟨in_doubles hp hw ha d,(mem_filter.mp hd).2.2⟩
  have hi := partial_sum (goodSet w) (evenFirst w) step2 (fun t => 2*(p:ℤ)-delta G t)
    (step_inj hp hw ha) hs (fun t => by change 0 ≤ 2*(p:ℤ)-delta G t;have := delta_bounds G t;omega)
  have hh := sum_le_sum (s:=goodSet w)
    (fun d _ => (show 2*delta G d ≤ 2*(p:ℤ)-delta G (step2 d) by
      linarith only [delta_double hg d]))
  have h1 := hh.trans hi
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at h1
  unfold amount
  linarith only [h1]


end Erdos176.Cap
