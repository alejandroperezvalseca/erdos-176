import Erdos176.Layers.Coefficients

/-! The larger error count in an opposite pair pays for either of its representatives. -/
namespace Erdos176.Charges
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))} {G : ZMod (k+1) → ℤ}

def cover (k j : ℕ) (m : ℤ) := 2*(m+min m (min (2*(j:ℤ)+2) ((k:ℤ)+1-m)))
def loadAt (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  cover k j (pairCount k h j f d)
def load (k h j : ℕ) (f : ℕ → ℤ) :=
  ∑ d ∈ initial (model k h f), loadAt k h j f d

lemma one (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) (hj : 2*j<k)
    (d : ZMod (k+1)) :
    4*errors k h j f d ≤ loadAt k h j f d := by
  have hh := abs_le.mp (skew_bounds safe hk hp hj d).2.1
  have hn := (values safe hk hp hj d).1
  have hu : 0 ≤ errors k h j f (d+h) := misses_nonneg ..
  unfold skewCount at hh
  unfold loadAt cover pairCount
  omega

lemma subset_load (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) (hj : 2*j<k)
    (hs : separate S h) : (∑ d ∈ S, loadAt k h j f d) ≤ load k h j f := by
  have hn (a : ZMod (k+1)) : 0 ≤ loadAt k h j f a :=
    le_trans (mul_nonneg (by decide : (0:ℤ) ≤ 4) (misses_nonneg ..)) (one safe hk hp hj a)
  have he := Diagonal.separate_union hs (loadAt k h j f) hn
  have hw := model_binary k h f
  have ha := model_anti hp f
  rw [← half_split hp (initial_sep hp hw ha) (count_initial hp hw ha)] at he
  simp only [loadAt,opposite_count hp] at he
  unfold load loadAt
  omega

lemma available (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 2*j<k) (hs : separate S h) :
    4*(∑ d ∈ S, errors k h j f d) ≤ load k h j f ∧
    4*(∑ d ∈ S, errors k h j f (d+h)) ≤ load k h j f := by
  have hu := subset_load safe hk hp hj hs
  rw [mul_sum,mul_sum]
  constructor
  · exact (sum_le_sum (fun d _ => one safe hk hp hj d)).trans hu
  refine le_trans (sum_le_sum (fun d _ => one safe hk hp hj (d+h))) ?_
  simpa only [loadAt,opposite_count hp] using hu

lemma at_multiple (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 2*j<k) (r : ℕ) (hs : separate (S.image (mult (k+1) r)) h)
    (hi : Set.InjOn (mult (k+1) r) (S : Set (ZMod (k+1)))) :
    4*(∑ d ∈ S, errors k h j f (mult (k+1) r d)) ≤ load k h j f ∧
    4*(∑ d ∈ S, errors k h j f (mult (k+1) r d+h)) ≤ load k h j f := by
  have he := available safe hk hp hj hs
  rwa [sum_image hi,sum_image hi] at he

lemma four (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 2*j<k) (hc : Nat.Coprime 3 (k+1)) (hs : separate S h) :
    (∑ d ∈ S, Diagonal.groupCost k h j f d) ≤ load k h j f ∧
    (∑ d ∈ S, paidFour k h j f d) ≤ load k h j f := by
  have hs' := even_sep hp hh S 2 (Or.inl rfl)
  have hi : Set.InjOn (mult (k+1) 4) (S : Set (ZMod (k+1))) := by
    rw [times_four]
    intro a ha b hb he
    apply double_injective hp hs ha hb
    exact double_injective hp hs' (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) he
  have ha := available safe hk hp hj hs
  have hb := at_multiple safe hk hp hj 2 hs' (double_injective hp hs)
  have hd := at_multiple safe hk hp hj 3 (triple_sep hp hs hc) (triple_injective hc).injOn
  have he := at_multiple safe hk hp hj 4 (even_sep hp hh S 4 (Or.inr rfl)) hi
  simp only [Diagonal.groupCost,paidFour,sum_add_distrib]
  constructor <;> linarith only [ha,hb,hd,he]

#print axioms four

end Erdos176.Charges
