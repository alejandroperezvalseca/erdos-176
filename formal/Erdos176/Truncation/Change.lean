import Erdos176.Interior.Light

/-! A second threshold for the change count. Use doubling below p/3
and the sign change of the alternating word above it. -/
namespace Erdos176.Truncation
open Finset Four Stability Cycle Grid Cap Interior
variable {p h : ℕ} [NeZero p] {w G : ZMod p → ℤ}
set_option maxHeartbeats 850000

def short (G : ZMod p → ℤ) (d : ZMod p) := min (6*delta G d) (2*(p:ℤ))

lemma by_double (hp : p=2*h) (hw : binary w) (ha : anti w h) (hh : h%2=1)
    (hg : binary G) (hl : 3*imbalance G ≤ (p:ℤ)) :
    2*(p:ℤ)*amount G (doubles w) ≤
      ((p:ℤ)-imbalance G)*∑ d ∈ initial w, short G d := by
  have he (d) (hd : d ∈ initial w) :
      2*(p:ℤ)*delta G (step2 d) ≤ ((p:ℤ)-imbalance G)*short G d := by
    have hu := (twist_bounds hp hh hg
      (show step2 d ∈ doubles w from mem_image_of_mem step2 hd)).1
    unfold short
    rcases le_total (6*delta G d) (2*(p:ℤ)) with h0|h0
    · rw [min_eq_left h0]
      have hd' : delta G (step2 d) ≤ 2*delta G d := by
        unfold step2
        linarith only [(compare_delta hg d d).1]
      linarith only [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α:=ℤ) p),
        mul_le_mul_of_nonneg_right hl (delta_bounds G d).1]
    rw [min_eq_right h0,mul_comm ((p:ℤ)-imbalance G)]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  rw [amount,doubles,sum_image (inj_initial hp hw ha),mul_sum,mul_sum]
  exact sum_le_sum he

lemma by_twist (hp : p=2*h) (hw : binary w) (ha : anti w h) (hh : h%2=1)
    (hg : binary G) (hl : (p:ℤ) ≤ 3*imbalance G) (hu : 2*imbalance G ≤ (p:ℤ)) :
    2*(p:ℤ)*amount G (doubles w) ≤
      ((p:ℤ)-imbalance G)*∑ d ∈ initial w, short G d := by
  let g := imbalance G
  have he (d) (hd : d ∈ doubles w) :
      2*(p:ℤ)*delta G d ≤ ((p:ℤ)-g)*short G d := by
    unfold short
    rcases le_total (6*delta G d) (2*(p:ℤ)) with h0|h0
    · rw [min_eq_left h0]
      have hx : 0 ≤ 4*(p:ℤ)-6*g := by unfold g;omega
      linarith only [mul_nonneg hx (delta_bounds G d).1]
    rw [min_eq_right h0,mul_comm ((p:ℤ)-g)]
    exact mul_le_mul_of_nonneg_left (twist_bounds hp hh hg hd).1 (by positivity)
  have ho (d) (hd : d ∈ doubles w) :
      ((p:ℤ)-g)*(2*p) ≤ ((p:ℤ)-g)*short G (d+(h:ZMod p)) := by
    have hs := (twist_bounds hp hh hg hd).2
    rw [short,min_eq_right (by omega : 2*(p:ℤ) ≤ 6*delta G (d+(h:ZMod p)))]
  have hx := sum_floor hp hw ha hh (short G) _ _ _ he ho
  have hr := mul_le_mul_of_nonneg_left (first_ceiling hp hh hg w)
    (by positivity : 0 ≤ 2*(p:ℤ))
  unfold g at hx
  linarith only [hx,hr]

lemma short_lower (hp : p=2*h) (hw : binary w) (ha : anti w h) (hh : h%2=1)
    (hg : binary G) (ht : (p:ℤ)^2-4 ≤ 2*amount G univ) (hl : 2*imbalance G ≤ (p:ℤ)) :
    (p:ℤ)*(p+imbalance G)-8 ≤ 2*∑ d ∈ initial w, short G d := by
  have he : 2*(p:ℤ)*amount G (doubles w) ≤
      ((p:ℤ)-imbalance G)*∑ d ∈ initial w, short G d := by
    rcases le_total (3*imbalance G) (p:ℤ) with h0|h0
    · exact by_double hp hw ha hh hg h0
    · exact by_twist hp hw ha hh hg h0 hl
  have hx : 0 < (p:ℤ) := by exact_mod_cast NeZero.pos p
  have hy : (p:ℤ)^2-4-imbalance G^2 ≤ 4*amount G (doubles w) := by
    linarith only [ht,even_total hp hw ha hh hg]
  apply le_of_mul_le_mul_left _ (by omega : 0 < (p:ℤ)-imbalance G)
  linarith only [he,mul_le_mul_of_nonneg_left hy hx.le,hl]

def blend (G : ZMod p → ℤ) (d : ZMod p) := 6*limited G d + short G d

theorem volume_bound (hp : p=2*h) (hw : binary w) (ha : anti w h) (hh : h%2=1)
    (hg : binary G) (ht : (p:ℤ)^2-4 ≤ 2*amount G univ) (hl : 2*imbalance G ≤ (p:ℤ)) :
    2*(p:ℤ)^2-16 ≤ ∑ d ∈ initial w, blend G d := by
  have he := short_lower hp hw ha hh hg ht hl
  simp only [blend,sum_add_distrib,← mul_sum]
  rcases le_total (3*imbalance G) (p:ℤ) with h0|h0
  · have hx := cover_double hp hw ha hg
    unfold volume at hx
    have hm := mul_le_mul_of_nonneg_left h0 (show 0 ≤ imbalance G from abs_nonneg _)
    linarith only [ht,he,hx,hm,even_total hp hw ha hh hg]
  have hx := light hp hw ha hh hg ht hl
  unfold volume at hx
  linarith only [he,hx,mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α:=ℤ) p)]

end Erdos176.Truncation
