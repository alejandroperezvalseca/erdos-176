import Erdos176.Interlace.ReadAll

/-! Moving the allowed columns by half a period preserves separation. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

lemma moved_budget (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 4*(2*j+2) ≤ k+1) (hs : separate S h) :
    4*((k:ℤ)-4*j-3)*(∑ d ∈ S, errors k h j f (d+h)) ≤ variance k j f := by
  let z := fun d : ZMod (k+1) => d+h
  have hi : Set.InjOn z (S : Set (ZMod (k+1))) := fun _ _ _ _ he => add_right_cancel he
  have ht : separate (S.image z) h := by
    intro x hx hh
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,he⟩ := mem_image.mp hh
    have eq : b = z y := add_right_cancel he
    rw [eq] at hb
    exact hs y hy hb
  have he := Diagonal.part_budget safe hk hp hj ht
  rw [sum_image hi] at he
  exact he

lemma multiplied (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 4*(2*j+2) ≤ k+1) (r : ℕ) (hs : separate (S.image (mult (k+1) r)) h)
    (hi : Set.InjOn (mult (k+1) r) (S : Set (ZMod (k+1)))) :
    4*((k:ℤ)-4*j-3)*(∑ d ∈ S, errors k h j f (mult (k+1) r d+h)) ≤ variance k j f := by
  have he := moved_budget safe hk hp hj hs
  rw [sum_image hi] at he
  exact he

lemma moved_four (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1) (hc : Nat.Coprime 3 (k+1)) (hs : separate S h) :
    ((k:ℤ)-4*j-3)*(∑ d ∈ S, paidFour k h j f d) ≤ variance k j f := by
  have hs' := even_sep hp hh S 2 (Or.inl rfl)
  have hi : Set.InjOn (mult (k+1) 4) (S : Set (ZMod (k+1))) := by
    rw [times_four]
    intro a ha b hb he
    apply double_injective hp hs ha hb
    exact double_injective hp hs' (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) he
  have ha := moved_budget safe hk hp hj hs
  have hb := multiplied safe hk hp hj 2 hs' (double_injective hp hs)
  have hd := multiplied safe hk hp hj 3 (triple_sep hp hs hc) (triple_injective hc).injOn
  have he := multiplied safe hk hp hj 4 (even_sep hp hh S 4 (Or.inr rfl)) hi
  simp only [paidFour,sum_add_distrib]
  linarith only [ha,hb,hd,he]

end Erdos176.Interlace
