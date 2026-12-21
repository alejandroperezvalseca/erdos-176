import Erdos176.Layers.Slots

/-! Compare the row indices from division by k and by k+1, in both orientations. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Mirror
variable {c e : ℤ} {l t a : ℕ}

structure Position (k l : ℕ) (x c : ℤ) : Prop where
  lower : (l:ℤ) ≤ c
  start : (k:ℤ)*c ≤ x
  stop : x < (k:ℤ)*(c+1)

lemma position (_hk : 1 ≤ k) (hx : (k:ℤ)*l ≤ x)
    (hu : (k:ℤ)*c ≤ x) (hv : x < (k:ℤ)*(c+1)) : Position k l x c := by
  refine ⟨?_,hu,hv⟩
  by_contra! h
  linarith only [hx,hv,mul_le_mul_of_nonneg_left (show c+1 ≤ l by omega) (Nat.cast_nonneg (α:=ℤ) k)]

lemma locate (hk : 1 ≤ k) (hb : b<k+1) (ht : t < height k a) :
    let X := Center.cell k a b t
    let C := X/k
    Position k (a+t) X C ∧
    Position k (a+(height k a-1-t)) ((k:ℤ)^2-1-X) ((k:ℤ)-1-C) := by
  let X := Center.cell k a b t
  let C := X/k
  have hk' : (0:ℤ) < k := by omega
  have he := Int.emod_add_mul_ediv X k
  have hl := Int.emod_nonneg X hk'.ne'
  have hu := Int.emod_lt_of_pos X hk'
  have h1 : (k:ℤ)*C ≤ X := by unfold C;omega
  have h2 : X < (k:ℤ)*(C+1) := by unfold C;linarith
  have hx : X=((a:ℤ)+t)*(k+1)+b := rfl
  constructor
  · apply position hk _ h1 h2
    rw [Nat.cast_add]
    linarith only [hx,Nat.cast_nonneg (α:=ℤ) a,Nat.cast_nonneg (α:=ℤ) t,Nat.cast_nonneg (α:=ℤ) b]
  apply position hk
  · have hh : ((a+(height k a-1-t):ℕ):ℤ) = (k:ℤ)-2-a-t := by unfold height at *;omega
    rw [hh]
    have h3 : (b:ℤ) ≤ k := by omega
    have h4 : (a:ℤ)+t+1 ≤ k := by unfold height at ht;omega
    change _ ≤ (k:ℤ)^2-1-X
    linarith only [hx,h3,h4]
  · change (k:ℤ)*(k-1-C) ≤ (k:ℤ)^2-1-X
    linarith only [h2]
  · change (k:ℤ)^2-1-X < k*(k-1-C+1)
    linarith only [h1]

lemma gap_eq (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1) :
    ((k-(i+j):ℕ):ℤ) = gap k i j := by
  unfold Mirror.gap
  omega

lemma places_mem (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1) {H : ℕ}
    (ht : 0 ≤ e) (hu : e < i)
    (he : ((i:ℤ)+j)*l+gap k i j*e < H) :
    e.toNat ∈ places i (i+j) (k-(i+j)) H l := by
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega),?_⟩
  apply Int.ofNat_lt.mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,gap_eq hi hj,Int.toNat_of_nonneg ht]
  exact he

end Erdos176.Layers
