import Erdos176.Interior.Twist

/-!
Test a separated set of failing steps together. The second observation
uses the early position on the steps that fail the first test, and the
late one on all other steps. Each role is still injective.
-/
namespace Erdos176.Interior
open Finset Four Stability Cycle Grid Cap
variable {p h : ℕ} [NeZero p] {w G : ZMod p → ℤ}
set_option maxHeartbeats 650000

def oddFail (w : ZMod p → ℤ) := univ.filter (fun d => d ∉ doubles w ∧ ¬passes w d)

lemma oddFail_sep (hp : p=2*h) (hw : binary w) (ha : anti w h) (hh : h%2=1) :
    separate (oddFail w) h := by
  have he (x : ZMod p) (hx : x.val%2=0) : x ∈ doubles w := by
    have hu := in_doubles hp hw ha ((x.val/2:ℕ):ZMod p)
    rw [step2,← Nat.cast_add,show x.val/2+x.val/2=x.val by omega,ZMod.natCast_zmod_val] at hu
    exact hu
  intro d hd hd'
  have hu : d.val%2 ≠ 0 := fun h => (mem_filter.mp hd).2.1 (he d h)
  apply (mem_filter.mp hd').2.1
  apply he
  rw [parity_add hp,val_cast h (by omega)]
  omega

lemma missing_mass (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G) :
    amount G univ ≤ amount G (doubles w)+amount G (oddFail w)+(p:ℤ)*(evenFirst w).card := by
  have hh : amount G univ ≤ amount G (doubles w)+amount G (oddFail w)+amount G (goodSet w) := by
    have he : doubles w = univ.filter (fun d => d ∈ doubles w) := by ext; simp
    unfold amount oddFail goodSet
    conv => rhs; lhs; lhs; rw [he]
    simp only [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro d _
    have := (delta_bounds G d).1
    by_cases h : d ∈ doubles w <;> by_cases he' : passes w d <;> simp [h,he',this]
  linarith only [hh,double_even_first hp hw ha hg,part_nonneg G (evenFirst w)]

def atTwo (w : ZMod p → ℤ) (d : ZMod p) := decide (allowed w d)

def sharedCost (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ)
    (S : Finset (ZMod (k+1))) (i j : ℕ) :=
  role k w f S 1 (fun _ => true) i j +
    role k w f S 2 (atTwo w) i j +
    role k w f S 3 (atThree w) i j +
    role k w f S 4 (fun _ => false) i j

section
variable {k : ℕ} {f : ℕ → ℤ} {u : ZMod (k+1) → ℤ} {S : Finset (ZMod (k+1))}

lemma tally_shared (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hw : binary u) (ha : anti u h) (hh : h%2=1) (hc : Nat.Coprime 3 (k+1))
    (hs : separate S h) :
    (∑ i ∈ range k, ∑ j ∈ range k, sharedCost k u f S i j) ≤
      2*(distance k u f + ((k:ℤ)+1)) := by
  have h1 := one_sector safe hk hp hw ha hs
  have h2 := role_limit u f S 2 (atTwo u) hk
    (by intro; simp [valid]) (double_injective hp hs)
  have h3 := role_limit u f S 3 (atThree u) hk
    (by intro;unfold valid; omega) (triple_injective hc).injOn
  have hs' := even_sep hp hh S 2 (Or.inl rfl)
  have hi : Set.InjOn (mult (k+1) 4) (S : Set (ZMod (k+1))) := by
    rw [times_four]
    intro a ha' b hb' he
    apply double_injective hp hs ha' hb'
    exact double_injective hp hs' (mem_image_of_mem _ ha') (mem_image_of_mem _ hb') he
  have h4 := role_limit u f S 4 (fun _ => false) hk (by intro; simp [valid]) hi
  have h5 := sector_limit safe (by omega) hp hw ha hs'
  have h6 := sector_limit safe (by omega) hp hw ha (triple_sep hp hs hc)
  have h7 := sector_limit safe (by omega) hp hw ha (even_sep hp hh S 4 (Or.inr rfl))
  simp only [sharedCost,sum_add_distrib]
  linarith only [h1,h2,h3,h4,h5,h6,h7]

lemma count_shared (safe : Safe (k^2) k f) (hk : 5 ≤ k) (u : ZMod (k+1) → ℤ) :
    Grid.square k (failed u (maincol k f) (oddFail u)) ≤
      (∑ i ∈ range k, ∑ j ∈ range k, sharedCost k u f (oddFail u) i j)+7*(k:ℤ) := by
  apply sum_failures safe hk
  · intro i j
    unfold sharedCost
    repeat' first | apply add_nonneg | apply role_nonneg
  intro i j hj hi hx hd
  have hf := (mem_filter.mp hd).2.2
  by_cases hh : allowed u (Grid.diff k i j)
  · have hl : Grid.diff k i j ∈ later u :=
      mem_filter.mpr ⟨mem_univ _,hh,fun h => hf ⟨hh,h⟩⟩
    have he := fails_late safe hk hi hj hx hl
    simpa only [sharedCost,lateCost,role,if_pos hd,if_pos hl,atTwo,decide_eq_true hh] using he
  · have hl : Grid.diff k i j ∈ initial u := mem_filter.mpr ⟨mem_univ _,hh⟩
    have he := fails_early safe hk hi hj hx hl
    have h3 := Cycle.cost_nonneg u f (atThree u (Grid.diff k i j)) 3 i j
    have h4 := Cycle.cost_nonneg u f false 4 i j
    simp only [sharedCost,shortCost,role,if_pos hd,if_pos hl,atTwo,decide_eq_false hh] at he ⊢
    linarith only [he,h3,h4]

lemma odd_limit (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hw : binary u) (ha : anti u h) (hh : h%2=1) (hc : Nat.Coprime 3 (k+1)) :
    amount (maincol k f) (oddFail u) ≤ 4*distance k u f+22*k+4 := by
  have hg : binary (maincol k f) := fun _ => safe.sign _
  linarith only [(border_count hw hg (oddFail u)).2,count_shared safe hk u,
    tally_shared safe hk hp hw ha hh hc (oddFail_sep hp hw ha hh)]

end
end Erdos176.Interior
