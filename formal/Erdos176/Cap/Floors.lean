import Erdos176.Cap.Parity

/-! Sum pointwise lower bounds over the two types of even residues. -/
namespace Erdos176.Cap
open Finset Four Stability Cycle Grid
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable [NeZero p] {h : ℕ} {w G : ZMod p → ℤ}

lemma total_upper (hg : binary G) :
    2*amount G univ ≤ (p:ℤ)^2 := by
  unfold amount
  linarith only [all_delta hg,sq_nonneg (∑ i, G i)]

lemma part_nonneg (G : ZMod p → ℤ) (S : Finset (ZMod p)) : 0 ≤ amount G S :=
  sum_nonneg (fun _ _ => (delta_bounds _ _).1)

lemma sum_floor (hp : p=2*h) (hw : binary w) (ha : anti w h) (hh : h%2=1)
    (H : ZMod p → ℤ) (a s r : ℤ)
    (hx : ∀ d ∈ doubles w, s*delta G d ≤ a*H d)
    (hy : ∀ d ∈ doubles w, r ≤ a*H (d+(h:ZMod p))) :
    s*(amount G (doubles w)-amount G (evenFirst w))+r*(evenFirst w).card ≤
      a*∑ d ∈ initial w, H d := by
  have h1 := sum_le_sum (s:=outside w) (fun d hd => hx d (mem_filter.mp hd).1)
  have h2 := sum_le_sum (s:=evenFirst w) (fun d hd => hy d (mem_filter.mp hd).1)
  rw [← mul_sum,← mul_sum] at h1
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h2
  rw [initial_decomp hp hw ha hh,even_decomp,add_sub_cancel_left,mul_add,mul_comm r]
  exact add_le_add h1 h2

lemma first_estimate (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G)
    (hh : h%2=1) :
    (p:ℤ)*amount G (evenFirst w) ≤ 4*amount G (doubles w)*(evenFirst w).card ∧
    (p:ℤ)*(amount G (doubles w)-amount G (evenFirst w))+
      (2*amount G univ-4*amount G (doubles w))*(evenFirst w).card ≤ (p:ℤ)*amount G (initial w) := by
  constructor
  · have hh' := sum_le_sum (s:=evenFirst w) (fun _ hd =>
      (parity_bounds hp hw ha hg hh (mem_filter.mp hd).1).1)
    rw [← mul_sum,sum_const,nsmul_eq_mul,mul_comm] at hh'
    unfold amount at hh' ⊢
    linarith only [hh']
  · exact sum_floor hp hw ha hh (delta G) _ _ _ (fun _ _ => le_rfl)
      (fun _ hd => (parity_bounds hp hw ha hg hh hd).2)

lemma vol_estimate (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G)
    (hh : h%2=1) (he : 3*amount G (doubles w) ≤ amount G univ) :
    9*(p:ℤ)*(amount G (doubles w)-amount G (evenFirst w))+
      8*amount G univ*(evenFirst w).card ≤ 6*(p:ℤ)*volume G (initial w) := by
  have hn := total_upper hg
  have h0 : (0:ℤ) ≤ p := by omega
  apply sum_floor hp hw ha hh (limited G)
  · intro d hd
    have hu := (parity_bounds hp hw ha hg hh hd).1
    have hx := mul_nonneg h0 (delta_bounds G d).1
    unfold limited
    rcases le_total (2*delta G d) (p:ℤ) with hz|hz
    · rw [min_eq_left hz]
      linarith only [hx]
    · rw [min_eq_right hz]
      linarith only [hu,he,hn]
  · intro d hd
    have hu := (parity_bounds hp hw ha hg hh hd).2
    unfold limited
    rcases le_total (2*delta G (d+(h:ZMod p))) (p:ℤ) with hz|hz
    · rw [min_eq_left hz]
      linarith only [he,hu]
    · rw [min_eq_right hz]
      linarith only [hn,sq_nonneg (p:ℤ)]

lemma vol_sharp (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G)
    (hh : h%2=1) (he : 4*amount G (doubles w) ≤ amount G univ) :
    2*amount G univ*(evenFirst w).card ≤ (p:ℤ)*volume G (initial w) := by
  have hn := total_upper hg
  rw [← zero_add (2*amount G univ*_),← zero_mul (amount G (doubles w)-amount G (evenFirst w))]
  apply sum_floor hp hw ha hh (limited G)
  · intro d _
    have := (delta_bounds G d).1
    rw [zero_mul]
    exact mul_nonneg (by omega) (by unfold limited; omega)
  · intro d hd
    have hu := (parity_bounds hp hw ha hg hh hd).2
    unfold limited
    rcases le_total (2*delta G (d+(h:ZMod p))) (p:ℤ) with hz|hz
    · rw [min_eq_left hz]
      linarith only [he,hu]
    · rw [min_eq_right hz]
      linarith only [hn]


end Erdos176.Cap
