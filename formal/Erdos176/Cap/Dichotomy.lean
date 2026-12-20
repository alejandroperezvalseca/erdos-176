import Erdos176.Cap.Floors

/-! When the truncated first test is small, the second test supplies the missing changes. -/
namespace Erdos176.Cap
open Finset Four Stability Cycle Grid
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


lemma few_aux (p T V e r a : ℤ)
    (hp : 0 < p) (hV : 0 ≤ V) (hs : 3*V < T) (hr : r ≤ e)
    (hf : p*r ≤ 4*e*a) (h1 : 9*p*(e-r)+8*T*a ≤ 6*p*V)
    (h2 : 4*e ≤ T → 2*T*a ≤ p*V) : 6*a ≤ p := by
  have ht : 0 < T := by omega
  have he : 4*a < p := by
    by_contra hb
    linarith only [mul_lt_mul_of_pos_left hs hp, mul_le_mul_of_nonneg_left
      (le_of_not_gt hb) ht.le, mul_nonneg hp.le (sub_nonneg.mpr hr), h1]
  have hx : 4*e ≤ T := by
    by_contra hb
    have hu : 0 ≤ (p-4*a)*(9*e-2*T) :=
      mul_nonneg (by omega) (by omega)
    linarith only [hu,hf,h1,mul_lt_mul_of_pos_left hs hp]
  by_contra hb
  linarith only [h2 hx,mul_lt_mul_of_pos_left hs hp,
    mul_le_mul_of_nonneg_left (lt_of_not_ge hb).le ht.le]

lemma remaining_aux (p T i j c e r a : ℤ) (hp : 0 < p) (he : 0 ≤ e)
    (ht : 2*T ≤ p^2) (hs : T=i+j+c) (ha : 6*a ≤ p)
    (hf : p*r ≤ 4*e*a) (h1 : p*(e-r)+(2*T-4*e)*a ≤ p*i)
    (h2 : 2*c+r ≤ 2*p*a) : 8*T-p^2 ≤ 6*(2*i+j) := by
  have hn := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ht)
  have hm := mul_nonneg (sub_nonneg.mpr ha) he
  apply le_of_mul_le_mul_left _ hp
  linarith only [hn,hm,hf,h1,mul_le_mul_of_nonneg_left h2 hp.le,congrArg (p*·) hs]

variable [NeZero p] {h : ℕ} {w G : ZMod p → ℤ}

lemma odd_alternative (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G)
    (hh : h%2=1) :
    amount G univ ≤ 3*volume G (initial w) ∨
    8*amount G univ-(p:ℤ)^2 ≤ 6*(2*amount G (initial w)+amount G (later w)) := by
  by_cases hv : amount G univ ≤ 3*volume G (initial w)
  · exact Or.inl hv
  right
  have hpos : (0:ℤ)<p := by exact_mod_cast NeZero.pos p
  have he := cover_double hp hw ha hg
  have hr : amount G (evenFirst w) ≤ amount G (doubles w) := by
    rw [even_decomp]
    exact le_add_of_nonneg_right (part_nonneg _ _)
  have hx := first_estimate hp hw ha hg hh
  have hy := few_aux _ _ _ _ _ _ hpos ((part_nonneg _ _).trans he) (lt_of_not_ge hv) hr
    hx.1 (vol_estimate hp hw ha hg hh (by omega)) (vol_sharp hp hw ha hg hh)
  exact remaining_aux _ _ _ _ _ _ _ _ hpos (part_nonneg _ _) (total_upper hg)
    (three_sets w G) hy hx.1 hx.2 (double_even_first hp hw ha hg)


end Erdos176.Cap
