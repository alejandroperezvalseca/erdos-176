import Erdos176.Smooth.ExteriorDiff

/-! Any surviving portion of a row of short steps extends to a valid k-term progression. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {S : Finset ℤ} {t a : ℤ}

lemma partial_sum (safe : Safe (k^2) k f) {A D : ℤ} (hD : D ≠ 0) (ha : inside k A)
    (hb : inside k (A+((k-1:ℕ):ℤ)*D)) {F : ℤ → ℤ} (g : ℤ → ℕ)
    (ht : ∀ d ∈ S, g d < k) (hi : Set.InjOn g ↑S)
    (he : ∀ d ∈ S, F d = atIdx f (A+g d*D)) :
    |∑ d ∈ S, F d| ≤ 1+k-(S.card:ℤ) := by
  let R (i : ℕ) := atIdx f (A+i*D)
  have hs : S.image g ⊆ range k := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (ht _ hd)
  have hh : |∑ i ∈ range k, R i| ≤ 1 := signed_small safe A D hD ha.1 ha.2 hb.1 hb.2
  have hp : |∑ i ∈ range k \ S.image g, R i| ≤ (k:ℤ)-S.card := by
    have hu : ∀ i, |R i| = (1:ℤ) := by
      intro i
      unfold R
      rcases at_sign safe.sign (A+i*D) with h|h <;> simp [h]
    apply (abs_sum_le_sum_abs _ _).trans
    have hn := card_le_card hs
    rw [card_range,card_image_of_injOn hi] at hn
    simp only [hu,sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,card_range,
      card_image_of_injOn hi,Nat.cast_sub hn,mul_one,le_refl]
  have hx := sum_sdiff hs (f:=R)
  have hc : (∑ d ∈ S, F d)=∑ i ∈ S.image g, R i := by
    rw [sum_image hi]
    exact sum_congr rfl he
  rw [hc,show (∑ i ∈ S.image g, R i) =
    (∑ i ∈ range k, R i)-(∑ i ∈ range k \ S.image g, R i) by omega]
  exact (abs_sub _ _).trans (by linarith only [hh,hp])

lemma limited_span (ha : a ∈ used k x) (hd : d ∈ used k x) : d-a < k := by
  obtain ⟨i,hi,he⟩ := mem_image.mp (mem_erase.mp ha).2
  obtain ⟨j,hj,hf⟩ := mem_image.mp (mem_erase.mp hd).2
  rw [mem_range] at hi hj
  omega

lemma extend_row (safe : Safe (k^2) k f) (ht : 1 ≤ t) (hu : 2*t ≤ k)
    (hs : S ⊆ used k x) (hx : ∀ d ∈ S, core k 0 (x-t*d)) :
    |∑ d ∈ S, atIdx f (x-t*d)| ≤ 1+k-(S.card:ℤ) := by
  by_cases hn : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,card_empty]
    simp
    omega
  let l := S.min' hn
  let u := S.max' hn
  have hl : l ∈ S := min'_mem S hn
  have hr : u ∈ S := max'_mem S hn
  have hl' : ∀ d ∈ S, l≤d := fun d hd => min'_le S d hd
  have hr' : ∀ d ∈ S, d≤u := fun d hd => le_max' S d hd
  have hk : 1 ≤ k := by omega
  by_cases hm : 0 ≤ x-t*l-((k:ℤ)-1)*t
  · have hb := core_in (hx _ hl)
    refine partial_sum safe (D:=-t) (by omega) hb ?_ (fun d => (d-l).toNat) ?_ ?_ ?_
    · rw [Nat.cast_sub hk,Nat.cast_one]
      have hv := mul_nonneg (show 0 ≤ (k:ℤ)-1 by omega) (show 0 ≤ t by omega)
      exact ⟨by linarith only [hm],by linarith only [hv,hb.2]⟩
    · exact fun d hd => by dsimp only; have := limited_span (hs hl) (hs hd); omega
    · intro a ha b hb' he
      dsimp only at he
      have := hl' _ ha
      have := hl' _ hb'
      omega
    · intro d hd
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hl' _ hd))]
      congr 1
      ring
  have hb := core_in (hx _ hr)
  refine partial_sum safe (D:=t) (by omega) hb ?_ (fun d => (u-d).toNat) ?_ ?_ ?_
  · rw [Nat.cast_sub hk,Nat.cast_one]
    have hv := mul_nonneg (show 0 ≤ (k:ℤ)-1 by omega) (show 0 ≤ t by omega)
    have hw := mul_le_mul_of_nonneg_left hu (show 0 ≤ (k:ℤ) by omega)
    have hv' := mul_le_mul_of_nonneg_left (hl' _ hr) (show 0 ≤ t by omega)
    exact ⟨by linarith only [hv,hb.1],by linarith only [hw,ht,hv',hm]⟩
  · exact fun d hd => by dsimp only; have := limited_span (hs hd) (hs hr); omega
  · intro a ha b hb' he
    dsimp only at he
    have := hr' _ ha
    have := hr' _ hb'
    omega
  · intro d hd
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hr' _ hd))]
    congr 1
    ring

end Erdos176.Smooth
