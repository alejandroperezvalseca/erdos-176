import Erdos176.Interlace.Charges

/-! The total in a quartet is bounded in terms of just two adjacent shifts. -/
namespace Erdos176.Quartets
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

variable {u : ZMod (k+1)}

def around (H : ZMod (k+1) → ℤ) (u : ZMod (k+1)) (h : ℕ) (d : ZMod (k+1)) :=
  H d + H (d+u) + H (d+h) + H (d+u+h)

lemma raw_quarter (hp : k+1=2*h) (hu : u+u=(h:ZMod (k+1))) (hg : binary G)
    (d : ZMod (k+1)) :
    around (delta G) u h d ≤ 4*(delta G d+delta G (d+u)) ∧
    3*around (delta G) u h d ≤ 4*(delta G d+delta G (d+u))+4*((k:ℤ)+1) := by
  have h1 := compare_delta hg d u
  have h2 := compare_delta hg (d+u) u
  have h3 := compare_delta hg (d+h) u
  have h4 := compare_delta hg (d+u+h) u
  rw [add_assoc,hu] at h2
  rw [show d+h+u=d+u+h by ring] at h3
  rw [show d+u+h+u=d by
    rw [show d+u+h+u=d+(u+u+(h:ZMod (k+1))) by ring,hu,double_h h hp,add_zero]] at h4
  unfold around
  omega

lemma paired_quarter (hp : k+1=2*h) (hu : u+u=(h:ZMod (k+1)))
    (hf : Period.Signs f) (d : ZMod (k+1)) :
    3*around (combined k h f) u h d ≤
    4*(combined k h f d+combined k h f (d+u))+
      8*min (combined k h f d+combined k h f (d+u)) ((k:ℤ)+1) := by
  have he := raw_quarter hp hu (show binary (maincol k f) from fun _ => hf _) d
  have hh := raw_quarter hp hu (second_binary hf k h) d
  simp only [around,combined] at he hh ⊢
  omega

def select (w H : ZMod (k+1) → ℤ) (d : ZMod (k+1)) :=
  if allowed w d then 0 else H d

lemma around_adjacent (hp : k+1=2*h) (hu : u+u=(h:ZMod (k+1))) (hw : binary w)
    (ha : anti w h) {D H : ZMod (k+1) → ℤ}
    (ht : ∀ d ∈ initial w, d+u ∈ initial w → 6*around D u h d ≤ H d + H (d+u))
    (d : ZMod (k+1)) :
    6*around D u h d ≤ around (select w H) u h d := by
  have h4 (z : ZMod (k+1)) : z+h+h=z := by rw [add_assoc,double_h h hp,add_zero]
  have h5 (z : ZMod (k+1)) : z+u+u=z+h := by rw [add_assoc,hu]
  have h6 (z : ZMod (k+1)) : z+h+u=z+u+h := by ring
  have h0 := ht d
  have h1 := ht (d+u)
  have h2 := ht (d+h)
  have h3 := ht (d+u+h)
  simp only [initial,mem_filter,mem_univ,true_and,around,h4,h5,h6,select,opp_iff hw ha hp] at h0 h1 h2 h3 ⊢
  by_cases h7 : allowed w d <;> by_cases h8 : allowed w (d+u) <;>
    simp only [h7,h8,not_true_eq_false,not_false_eq_true,if_false,if_true,
      false_implies,true_implies] at h0 h1 h2 h3 ⊢ <;> omega

lemma sum_around (H : ZMod (k+1) → ℤ) (u : ZMod (k+1)) (h : ℕ) :
    (∑ d, around H u h d) = 4*∑ d, H d := by
  have he : (∑ d, H (d+u+h)) = ∑ d, H d := by
    simp_rw [add_assoc]
    exact shift_sum _ _
  simp only [around,sum_add_distrib,he,shift_sum]
  ring

lemma from_adjacent (hp : k+1=2*h) (hu : u+u=(h:ZMod (k+1))) (hw : binary w)
    (ha : anti w h) {D H : ZMod (k+1) → ℤ}
    (ht : ∀ d ∈ initial w, d+u ∈ initial w → 6*around D u h d ≤ H d + H (d+u)) :
    6*(∑ d, D d) ≤ ∑ d ∈ initial w, H d := by
  have he := sum_le_sum (s:=univ) (fun d _ => around_adjacent hp hu hw ha ht d)
  rw [← mul_sum,sum_around,sum_around] at he
  have hh : (∑ d, select w H d) = ∑ d ∈ initial w, H d := by
    simp only [initial,sum_filter,select,ite_not]
  rw [hh] at he
  linarith only [he]

end Erdos176.Quartets
