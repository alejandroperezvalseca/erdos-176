import Erdos176.Layers.Coordinates

/-! Bound extra steps that still reach the deeper strip. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Mirror
variable {c e : ℤ} {l t a : ℕ}

lemma upper_site (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1) (hl : i ≤ l)
    (hx : Position k l x c) (hd : (k:ℤ)^2 ≤ x+k*d)
    (hu : x+gap k i j*d ≤ ((k:ℤ)-1-j)*(k+1)) :
    (d+c-k).toNat ∈ places i (i+j) (k-(i+j)) ((k+1)*i-(i+j)) l ∧
    ((d+c-k).toNat:ℤ)+k-c=d := by
  have he : 0 ≤ d+c-k := by
    by_contra! h
    linarith only [hd,hx.stop,mul_le_mul_of_nonneg_left (show d+c+1 ≤ k by omega)
      (Nat.cast_nonneg (α:=ℤ) k)]
  have he' : ((i:ℤ)+j)*l+gap k i j*(d+c-k) < ((k:ℤ)+1)*i-(i+j) := by
    have hm := mul_le_mul_of_nonneg_left hx.lower (show 0 ≤ (i:ℤ)+j by omega)
    unfold Mirror.gap at hu ⊢
    linarith only [hx.start,hm,hu]
  have hh : d+c-k < i := by
    by_contra! h
    have h1 := mul_le_mul_of_nonneg_left (show (i:ℤ) ≤ l by omega) (show 0 ≤ (i:ℤ)+j by omega)
    have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ gap k i j by unfold Mirror.gap;omega)
    unfold Mirror.gap at he' h2
    linarith only [he',h1,h2,Nat.cast_nonneg (α:=ℤ) j]
  refine ⟨places_mem hi hj he hh ?_,by rw [Int.toNat_of_nonneg he];ring⟩
  apply lt_of_lt_of_le he'
  have hm := Int.ofNat_le.mpr (show (k+1)*i ≤ (k+1)*i-(i+j)+(i+j) by omega)
  push_cast at hm
  linarith only [hm]

lemma extra_count (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1) (hl : 0 < i) (hb : b<k+1) :
    (∑ t ∈ range (height k i), (Restore.validExtra k i j (Center.cell k i b t)).card) ≤
      slots i (i+j) (k-(i+j)) i ((k+1)*i-(i+j)) := by
  apply two_ends (by omega)
  intro t ht
  have hk : 1 ≤ k := by omega
  let X := Center.cell k i b t
  let C := X/k
  obtain ⟨h0,h1⟩ := locate hk hb (mem_range.mp ht)
  refine ⟨fun u => (u:ℤ)+k-C, fun u => -((u:ℤ)+k-((k:ℤ)-1-C)), ?_⟩
  intro d hd
  obtain ⟨ha,hu⟩ := mem_filter.mp hd
  have hv : ¬inside k (X+k*d) := by rw [← mem_steps hk];exact (mem_sdiff.mp ha).2
  change core k j (X+gap k j i*d) at hu
  rw [show gap k j i=gap k i j by unfold Mirror.gap;ring] at hu
  rw [mem_union]
  by_cases h : (k:ℤ)^2 ≤ X+k*d
  · obtain ⟨he,hd'⟩ := upper_site (d:=d) hi hj (by omega) h0 h hu.2.le
    exact Or.inl (mem_image.mpr ⟨_,he,hd'⟩)
  have he : X+k*d < 0 := lt_of_not_ge (fun hm => hv ⟨hm,lt_of_not_ge h⟩)
  obtain ⟨he',hd'⟩ := upper_site (d:= -d) hi hj (by omega) h1
    (by linarith only [he]) (by linarith only [hu.1])
  exact Or.inr (mem_image.mpr ⟨_,he',by rw [hd',neg_neg]⟩)

end Erdos176.Layers
