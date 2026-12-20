import Erdos176.Interior.Twist

/-! A cyclic diagonal with small alternating sum gives a large truncated count. -/
namespace Erdos176.Interior
open Finset Four Stability Cycle Grid Cap
variable {p h : ℕ} [NeZero p] {w G : ZMod p → ℤ}
set_option maxHeartbeats 650000

lemma large_total {k : ℕ} {f : ℕ → ℤ} (safe : Safe (k^2) k f) (hk : 1 ≤ k) :
    ((k:ℤ)+1)^2-4 ≤ 2*amount (maincol k f) univ := by
  let F := maincol k f
  have hg : binary F := fun _ => safe.sign _
  have hx : (∑ i ∈ range k, F i) = ap k f 0 (k+1) := by
    unfold ap
    apply sum_congr rfl
    intro i hi
    rw [zero_add]
    simp only [F,maincol,val_cast (p:=k+1) i (by have := mem_range.mp hi; omega)]
  have he : 0+(k-1)*(k+1)<k^2 := by have := width_square hk; omega
  have hu := abs_le.mp (safe.small 0 (k+1) (by omega) he)
  have hc : |∑ i, F i| ≤ 2 := by
    rw [← sum_range_cycle,sum_range_succ,hx,abs_le]
    rcases hg k with hm|hm <;> omega
  have hs := mul_self_le_mul_self (abs_nonneg _) hc
  rw [← sq,sq_abs] at hs
  have hh := all_delta hg
  rw [Nat.cast_add,Nat.cast_one] at hh
  change _ ≤ 2*∑ d, delta F d
  linarith only [hh,hs]

lemma first_ceiling (hp : p=2*h) (hh : h%2=1) (hg : binary G) (w : ZMod p → ℤ) :
    amount G (evenFirst w) ≤ ((p:ℤ)-imbalance G)*(evenFirst w).card := by
  have hx := sum_le_sum (s:=evenFirst w) (fun _ hd =>
    (twist_bounds hp hh hg (mem_filter.mp hd).1).1)
  rw [sum_const,nsmul_eq_mul,mul_comm] at hx
  exact hx

lemma low_volume (hp : p=2*h) (hw : binary w) (ha : anti w h) (hh : h%2=1)
    (hg : binary G) (hl : 2*imbalance G ≤ (p:ℤ)) :
    2*imbalance G*amount G (doubles w) ≤ ((p:ℤ)-imbalance G)*volume G (initial w) := by
  let g := imbalance G
  have hn : 0 ≤ g := abs_nonneg _
  have h0 : 0 ≤ (p:ℤ)-g := by unfold g; omega
  have he (d) (hd : d ∈ doubles w) :
      (p:ℤ)*delta G d ≤ ((p:ℤ)-g)*limited G d := by
    unfold limited
    rcases le_total (2*delta G d) (p:ℤ) with hz|hz
    · rw [min_eq_left hz]
      have h := mul_nonneg (show 0 ≤ (p:ℤ)-2*g by unfold g;omega) (delta_bounds G d).1
      linarith only [h]
    · rw [min_eq_right hz,mul_comm]
      exact mul_le_mul_of_nonneg_right (twist_bounds hp hh hg hd).1 (by positivity)
  have ho (d) (hd : d ∈ doubles w) :
      2*g*((p:ℤ)-g) ≤ ((p:ℤ)-g)*limited G (d+(h:ZMod p)) := by
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ h0
    exact le_min (mul_le_mul_of_nonneg_left (twist_bounds hp hh hg hd).2 (by decide)) hl
  have hx := sum_floor hp hw ha hh (limited G) _ _ _ he ho
  have hr := mul_le_mul_of_nonneg_left (first_ceiling hp hh hg w) (show 0 ≤ 2*g by positivity)
  have hm := mul_nonneg (show 0 ≤ (p:ℤ)-2*g by unfold g;omega) (part_nonneg G (outside w))
  rw [← show amount G (doubles w)-amount G (evenFirst w) = amount G (outside w) by
    rw [even_decomp,add_sub_cancel_left]] at hm
  unfold g at hx hr hm
  unfold volume
  linarith only [hx,hr,hm]

lemma low_aux (p g e V : ℤ) (hp : 0 < p) (hn : 0 ≤ g)
    (hl : 2*g ≤ p) (ht : p^2-4-g^2 ≤ 4*e)
    (he : e ≤ V) (hv : 2*g*e ≤ (p-g)*V) : 2*p^2-18 ≤ 9*V := by
  rcases le_total (3*g) p with h|h
  · have hh := mul_nonneg (show 0 ≤ p-3*g by omega) (show 0 ≤ p+3*g by omega)
    linarith only [hh,ht,he]
  · have hx := mul_nonneg (show 0 ≤ 3*g-p by omega) (show 0 ≤ 3*g+4*p by omega)
    have hy := mul_le_mul_of_nonneg_left ht hn
    have hz := mul_nonneg (show 0 ≤ p-2*g by omega) (show 0 ≤ (36:ℤ) by decide)
    apply le_of_mul_le_mul_left _ (show 0 < p-g by omega)
    linarith only [hy,hv,hz,mul_le_mul_of_nonneg_left hx (show 0 ≤ p-g by omega)]

lemma light (hp : p=2*h) (hw : binary w) (ha : anti w h) (hh : h%2=1)
    (hg : binary G) (ht : (p:ℤ)^2-4 ≤ 2*amount G univ) (hl : 2*imbalance G ≤ (p:ℤ)) :
    2*(p:ℤ)^2-18 ≤ 9*volume G (initial w) := by
  refine low_aux p (imbalance G) (amount G (doubles w)) _
    (by exact_mod_cast NeZero.pos p) (abs_nonneg _) hl ?_ (cover_double hp hw ha hg)
    (low_volume hp hw ha hh hg hl)
  linarith only [even_total hp hw ha hh hg,ht]

end Erdos176.Interior
