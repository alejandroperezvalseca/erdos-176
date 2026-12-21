import Erdos176.Charges.Ends
import Erdos176.Charges.Chain

/-! Combine the endpoint discount with the comparison of the strips. -/
namespace Erdos176.Charges
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

variable {g : Choice} {c : Price} {w : ℕ → ℤ}

lemma regroup (g : Choice) (hj : 2*j<k) (f : ℕ → ℤ) :
    rowSum (adjusted g k j) k j f =
      ((k:ℤ)-3)*g.scale k*part k g.M g.B g.v f j+
      k*((k:ℤ)-3)*g.scale k*g.charge k j +
        (if j=1 then ((k:ℤ)-3)*k*Layers.bonus g k f-
           ((k:ℤ)-3-2)*rate g k*k*variance k 1 f else 0) := by
  let z := if j=1 then ((k:ℤ)-3-2)*reduction g k*k else 0
  have he (b : ℕ) :
      (adjusted g k j).score |column k j f b| =
      (Layers.row g k 0 j).score |column k j f b| + z*spread k j f b := by
    have hh : (adjusted g k j).span = (height k j:ℤ) := span_eq g 0 hj
    rw [Row.score,Row.score,hh,span_eq g 0 hj,spread,← sq_abs (column k j f b)]
    simp only [adjusted,Layers.row,z]
    ring
  have hs : rowSum (adjusted g k j) k j f =
      rowSum (Layers.row g k 0 j) k j f + z*variance k j f := by
    simp only [rowSum,he,sum_add_distrib,← mul_sum,variance]
  rw [hs,Layers.regroup g 0 hj]
  unfold z rate Layers.correction
  split_ifs with h
  · subst j;ring
  · ring

lemma upper (hs : Period.Signs f) (hk : 11 ≤ k) (hm : 1<g.M) (hM : 2*g.M ≤ k)
    (hz : 0 ≤ rate g k)
    (he : frame g k f+9*k*Coupling.factor g k*discount k (variance k 0 f) ≤
      (k:ℤ)*(Layers.start g k+Layers.slope g k*variance k 0 f)) :
    (∑ j ∈ range g.M, rowSum (adjusted g k j) k j f) ≤ limit g k := by
  have ht := sum_congr (s₁:=range g.M) rfl fun j hj =>
    regroup g (by have := mem_range.mp hj;omega : 2*j<k) f
  rw [ht]
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos (mem_range.mpr hm)]
  have hc := mul_le_mul_of_nonneg_left (Coupling.trim_one hs (by omega : 3≤k) (by omega : 2 ≤ (k:ℤ)-3))
    (mul_nonneg (Nat.cast_nonneg (α:=ℤ) k) hz)
  have he' := mul_le_mul_of_nonneg_left he (by omega : (0:ℤ) ≤ k-3)
  unfold frame discount at he'
  unfold limit offset
  unfold rate reduction at hc ⊢
  linarith only [hc,he']

def Pass (g : Choice) (k : ℕ) (c : Price) (w : ℕ → ℤ) : Prop :=
  1 < g.M ∧ 8*g.M ≤ k+1 ∧ 2*g.L ≤ k ∧ 0 ≤ g.B ∧ 0 ≤ g.C ∧ 0 ≤ g.D ∧
  g.B*k ≤ 3*((k:ℤ)-1)*g.v 1 ∧ 0 ≤ rate g k ∧
  (∀ j ∈ range g.M, g.v j ≤ g.B ∧ 0 ≤ w j) ∧
  limit g k < bound g k c w ∧ 0 ≤ bottom (entry g k c w) g.M (k+1)

instance (g : Choice) (k : ℕ) (c : Price) (w : ℕ → ℤ) : Decidable (Pass g k c w) := by
  unfold Pass
  infer_instance

theorem exclude (safe : Safe (k^2) k f) (hk : 11 ≤ k) (hp : k+1=2*h)
    (ok : Pass g k c w) (hu : ∀ i, 0 ≤ g.u i) (ha : ∑ i ∈ range g.L, g.u i=g.A)
    (hv : ∀ i, 0 ≤ g.v i) (hz : g.v 0=0) (hf : c.Covers k h g.M f) : False := by
  obtain ⟨hm,hM,hl,hb,hc,hd,hi,hz',hw,hx,ht⟩ := ok
  have hs := Layers.norm safe (by omega) (by omega) hv hz (fun j hj => (hw j hj).1)
  have he := lower safe (by omega) hp hM (fun j hj => (hw j hj).2) ht hf
  have hr := affine_with_ends g safe hk (by omega) hm (by omega) hl hu ha hv hz hb hc hd hs hi
    _ (sharpen safe (by omega))
  exact (not_lt.mpr (he.trans (upper safe.sign hk hm (by omega) hz' hr))) hx

#print axioms exclude

end Erdos176.Charges
