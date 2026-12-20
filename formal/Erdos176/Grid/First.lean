import Erdos176.Grid.Quarter

/-! A transversal of the half-turn pairs carries at most three eighths of the possible changes. -/
namespace Erdos176.Grid
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable [NeZero p] {h : ℕ} {w G : ZMod p → ℤ}

def chosen (w G : ZMod p → ℤ) (d : ZMod p) :=
  if allowed w d then delta G d else 0

lemma four_choices (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G)
    (u : ZMod p) (hu : u+u = (h:ZMod p)) (d : ZMod p) :
    2*(chosen w G d+chosen w G (d+u)+chosen w G (d+h)+chosen w G (d+u+h)) ≤
      delta G d+delta G (d+u)+delta G (d+h)+delta G (d+u+h)+(p:ℤ) := by
  let a := (h:ZMod p)
  have he : a+a=0 := double_h h hp
  have ht : u+u+(u+u)=0 := by rw [hu];exact he
  have H (r : ZMod p) := quarter_difference hg r u ht
  have h0 := H d
  have h1 := H (d+u)
  have h2 := H (d+a)
  have h3 := H (d+u+a)
  simp only [hu] at h0 h1 h2 h3
  have h4 (z : ZMod p) : z+a+a=z := by rw [add_assoc,he,add_zero]
  have h5 (z : ZMod p) : z+u+u=z+a := by rw [add_assoc,hu]
  have h6 (z : ZMod p) : z+a+u=z+u+a := by ring
  change delta G (d+u)+delta G (d+u+u)-delta G (d+u+a)-delta G (d+u+u+a) ≤ p at h1
  change delta G (d+a)+delta G (d+a+u)-delta G (d+a+a)-delta G (d+a+u+a) ≤ p at h2
  change delta G (d+u+a)+delta G (d+u+a+u)-delta G (d+u+a+a)-delta G (d+u+a+u+a) ≤ p at h3
  simp only [h4,h5,h6] at h1 h2 h3
  unfold a at h1 h2 h3
  unfold chosen
  simp only [opp_iff hw ha hp]
  by_cases h7 : allowed w d <;> by_cases h8 : allowed w (d+u) <;>
    simp only [h7,h8,not_true_eq_false,not_false_eq_true,if_false,if_true] <;> omega

lemma first_delta (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G)
    (hh : h%2=0) :
    8*(∑ d ∈ firstSet w, delta G d) ≤ 3*(p:ℤ)^2 := by
  let u := ((h/2 : ℕ):ZMod p)
  have hu : u+u = (h:ZMod p) := by
    unfold u
    rw [← Nat.cast_add,show h/2+h/2=h by omega]
  have H := sum_le_sum (s:=univ) (fun d _ => four_choices hp hw ha hg u hu d)
  have hs (g : ZMod p → ℤ) : (∑ d, g (d+u+h)) = ∑ d, g d := by
    simp_rw [add_assoc]
    exact shift_sum _ _
  simp only [← mul_sum,sum_add_distrib,hs,shift_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at H
  have hh' : (∑ d, chosen w G d) = ∑ d ∈ firstSet w, delta G d := by
    simp only [firstSet,sum_filter,chosen]
  linarith only [H,hh',all_delta hg,sq_nonneg (∑ i, G i)]

lemma first_total (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G)
    (hh : h%2=0) :
    16*(∑ i, ∑ j, shortHit w G i j) ≤ 3*(p:ℤ)^2 := by
  simp_rw [short_row w G]
  rw [sum_comm]
  have he := sum_congr (s₁:=firstSet w) rfl (fun d _ => one_way hg d (hw d))
  rw [← mul_sum] at he
  linarith only [he,first_delta hp hw ha hg hh]


end Erdos176.Grid
