import Erdos176.Layers.Coordinates

/-! Bound the deleted steps from each deeper strip using the endpoint row indices. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Mirror
variable {c e : ℤ} {l t a : ℕ}

lemma lower_site (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1) (hl : 0 < i)
    (hx : Position k l x c) (hd : 0 ≤ x+k*d)
    (hu : x+gap k i j*d < (i:ℤ)*(k+1)+1)
    (hv : (i:ℤ)*(k+1)+e ≤ x+gap k i j*(-c)+gap k i j*rim i)
    (hw : x+gap k i j*d < (i:ℤ)*(k+1)+e) :
    (d+c).toNat ∈ places i (i+j) (k-(i+j)) ((k+1)*i+1) l ∧
    ((d+c).toNat:ℤ)-c=d := by
  have he : 0 ≤ d+c := by
    by_contra! h
    linarith only [hd,hx.stop,mul_le_mul_of_nonneg_left (show d+c ≤ -1 by omega)
      (Nat.cast_nonneg (α:=ℤ) k)]
  have hh : d+c < i := by
    rw [show rim i = i by unfold rim;omega] at hv
    by_contra! h
    linarith only [hv,hw,mul_le_mul_of_nonneg_left h
      (show 0 ≤ gap k i j by unfold Mirror.gap;omega)]
  refine ⟨places_mem hi hj he hh ?_,by rw [Int.toNat_of_nonneg he];ring⟩
  have hm := mul_le_mul_of_nonneg_left hx.lower (show 0 ≤ (i:ℤ)+j by omega)
  push_cast
  unfold Mirror.gap at hu ⊢
  linarith only [hx.start,hm,hu]

lemma leaves_count (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1) (hl : 0 < i) (hb : b<k+1) :
    (∑ t ∈ range (height k j), (leaves k i j (Center.cell k j b t)).card) ≤
      slots i (i+j) (k-(i+j)) j ((k+1)*i+1) := by
  apply two_ends (by omega)
  intro t ht
  have hk : 1 ≤ k := by omega
  let X := Center.cell k j b t
  let C := X/k
  have hx : core k j X := cell_core hb (mem_range.mp ht)
  obtain ⟨h0,h1⟩ := locate hk hb (mem_range.mp ht)
  refine ⟨fun u => (u:ℤ)-C, fun u => -((u:ℤ)-((k:ℤ)-1-C)), ?_⟩
  intro d hd
  obtain ⟨ha,hu⟩ := mem_filter.mp hd
  have hv : inside k (X+k*d) := ((mem_used hk).mp ha).2
  change ¬core k i (X+gap k i j*d) at hu
  rw [mem_union]
  by_cases h : X+gap k i j*d < (i:ℤ)*(k+1)
  · have hh := low hi hj hx.1 (d:= -C) (by linarith only [h0.start])
    obtain ⟨he,hd'⟩ := lower_site (d:=d) (e:=0) hi hj hl h0 hv.1
      (by change X+_ < _;omega) (by rw [add_zero];exact hh) (by rw [add_zero];exact h)
    exact Or.inl (mem_image.mpr ⟨_,he,hd'⟩)
  have he : ((k:ℤ)-1-i)*(k+1) ≤ X+gap k i j*d :=
    le_of_not_gt (fun hm => hu ⟨le_of_not_gt h,hm⟩)
  have hh := high hi hj (x:=(k:ℤ)^2-1-X) (d:= -((k:ℤ)-1-C))
    (by linarith only [hx.2]) (by linarith only [h1.start])
  have hy : (k:ℤ)^2-1-X+gap k i j*(-d) < (i:ℤ)*(k+1)+1 := by linarith only [he]
  obtain ⟨he',hd'⟩ := lower_site (d:= -d) (e:=1) hi hj hl h1
    (by linarith only [hv.2]) hy hh hy
  exact Or.inr (mem_image.mpr ⟨_,he',by rw [hd',neg_neg]⟩)

end Erdos176.Layers
