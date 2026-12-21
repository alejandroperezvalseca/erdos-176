import Erdos176.Layers.Cancel
import Erdos176.Layers.Floors

/-! Eliminate the initial variance and recover exactly the polynomial in the numerical test. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {g : Choice} {w : ℕ → ℤ}

lemma polynomial (g : Choice) (w : ℕ → ℤ) (hj : 2*j<k) (f : ℕ → ℤ) :
    rowSum (row g k w j) k j f = coeffW g k j*variance k j f +
      coeffS g k j*reading k j f + coeffA g k j*balance k j f := by
  have he (b : ℕ) :
      (row g k w j).score |column k j f b| =
      coeffW g k j*spread k j f b + coeffS g k j*(raw k j f b-16*j*spread k j f b) +
        coeffA g k j*((height k j:ℤ)-|column k j f b|) := by
    rw [Row.score,span_eq g w hj,spread,← sq_abs (column k j f b)]
    simp only [raw,row]
    ring
  simp only [rowSum,he,sum_add_distrib,← mul_sum,sum_sub_distrib,
    variance,reading,balance]

def correction (g : Choice) (k : ℕ) (f : ℕ → ℤ) :=
  ((k:ℤ)-3)*k*bonus g k f-((k:ℤ)-3-2)*slope g k*k*variance k 1 f

lemma regroup (g : Choice) (w : ℕ → ℤ) (hj : 2*j<k) (f : ℕ → ℤ) :
    rowSum (row g k w j) k j f =
      ((k:ℤ)-3)*g.scale k*part k g.M g.B g.v f j+
      k*((k:ℤ)-3)*g.scale k*g.charge k j + (if j=1 then correction g k f else 0) := by
  rw [polynomial g w hj]
  unfold coeffW coeffS coeffA correction part Choice.charge bonus
  dsimp only
  split_ifs with h
  · subst j;ring
  · ring

lemma row_upper (hs : Period.Signs f) (hk : 11 ≤ k) (hm : 1<g.M) (hM : 2*g.M ≤ k)
    (hz : 0 ≤ slope g k) (w : ℕ → ℤ)
    (he : frame g k f ≤ (k:ℤ)*(start g k+slope g k*variance k 0 f)) :
    (∑ j ∈ range g.M, rowSum (row g k w j) k j f) ≤ ceiling g k := by
  have ht := sum_congr (s₁:=range g.M) rfl fun j hj =>
    regroup g w (by have := mem_range.mp hj;omega : 2*j<k) f
  rw [ht]
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos (mem_range.mpr hm)]
  have hc := mul_le_mul_of_nonneg_left (Coupling.trim_one hs (by omega : 3≤k) (by omega : 2 ≤ (k:ℤ)-3))
    (mul_nonneg (Nat.cast_nonneg (α:=ℤ) k) hz)
  have he' := mul_le_mul_of_nonneg_left he (by omega : (0:ℤ) ≤ k-3)
  unfold frame at he'
  unfold correction ceiling
  linarith only [hc,he']

theorem impossible (safe : Safe (k^2) k f) (hk : 11 ≤ k) (hp : k+1=2*h)
    (ok : Ready g k w) (hu : ∀ i, 0 ≤ g.u i) (ha : ∑ i ∈ range g.L, g.u i=g.A)
    (hv : ∀ i, 0 ≤ g.v i) (hz : g.v 0=0)
    (ht : (∑ P ∈ field k, Mirror.both k g.M g.v f P ^2) ≤
      2*∑ j ∈ range g.M, capacity k g.M g.B g.v f j)
    (floors : ℕ → ℤ)
    (hf : ∀ j, 4*(2*j+2) ≤ k+1 → floors j ≤ paid (row g k w j) k h j f)
    (hx : ceiling g k < account g k w floors) : False := by
  have he := row_lower safe (by omega) hp ok (floors:=floors)
    (fun j hj => hf j (by have := ok.2.1;omega))
  obtain ⟨hm,hM,hl,hb,hc,hd,hi,hz',_⟩ := ok
  have hr := affine g safe hk (by omega) hm (by omega) hl hu ha hv hz hb hc hd ht hi
  exact (not_lt.mpr (he.trans (row_upper safe.sign hk hm (by omega) hz' w hr))) hx

#print axioms impossible

end Erdos176.Layers
