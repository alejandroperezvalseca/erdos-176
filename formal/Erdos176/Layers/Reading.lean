import Erdos176.Layers.Drift

/-! The cubic lower bound for each column, with the gains from moving the slot. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def amountIn (k j i : ℕ) (f : ℕ → ℤ) := ∑ x ∈ strip k j, incoming k j i f x
def amountOut (k j : ℕ) (f : ℕ → ℤ) := ∑ x ∈ strip k j, outgoing k j 0 f x
def raw (k j : ℕ) (f : ℕ → ℤ) (b : ℕ) :=
  let s := (height k j:ℤ)
  let t := |column k j f b|
  4*(s-t)*(s*s+t^2-4*t-8*(j:ℤ)*j)
def reading (k j : ℕ) (f : ℕ → ℤ) :=
  (∑ b ∈ range (k+1), raw k j f b)-16*j*variance k j f
def reserve (k j : ℕ) (f : ℕ → ℤ) :=
  8*bracket k (test k j f) (zsum k f)-reading k j f
def balance (k j : ℕ) (f : ℕ → ℤ) :=
  ∑ b ∈ range (k+1), ((height k j:ℤ)-|column k j f b|)

lemma in_nonneg (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : j≤k)
    (hi : i < j) : 0 ≤ amountIn k j i f :=
  sum_nonneg fun _ hx => incoming_pos safe hk (mem_filter.mp hx).2 hj hi

lemma out_nonneg (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : j≤k)
    (hi : 0 < j) : 0 ≤ amountOut k j f :=
  sum_nonneg fun _ hx => outgoing_pos safe hk (mem_filter.mp hx).2 hj hi

lemma raw_aux (k j V H U A : ℤ)
    (hs : |V| ≤ k-1-2*j) (hd : |H-V| ≤ 2*j)
    (ha : (k-1)^2-H^2-4*j*(k-1) ≤ 2*U)
    (hu : (k-1-2*j-|V|)*U+(k-1-2*j-|V|)*(V*H-2*|V|) ≤ A) :
    4*(k-1-2*j-|V|)*((k-1-2*j)*(k-1-2*j)+|V|^2-4*|V|-8*j*j) ≤ 8*A := by
  have hn := sub_nonneg.mpr hs
  have ha' := mul_le_mul_of_nonneg_left ha hn
  have hd' := mul_self_le_mul_self (abs_nonneg _) hd
  rw [← sq, sq_abs] at hd'
  have hc := mul_le_mul_of_nonneg_left hd' hn
  rw [sq_abs]
  linarith only [hu,ha',hc]

lemma raw_le (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 2*j<k) (hb : b<k+1) :
    raw k j f b ≤ 8*∑ r ∈ range (height k j),
      magnitude k j f (Center.cell k j b r)*Center.count k f (Center.cell k j b r) := by
  have h1 := Restore.restore_sum safe hk hj hb
  have h2 := Restore.weight_sum safe hk j hb
  have h3 := column_bound safe.sign k j b
  simp only [spread,height_int (by omega : 2*0<k),height_int hj,Nat.cast_zero,mul_zero,
    sub_zero] at h1 h2 h3
  simp only [raw,height_int hj]
  exact raw_aux _ _ _ _ _ _ h3 (Smooth.move_column safe.sign hj b) h1 h2

lemma reserve_lower (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 2*j<k) (hl : 0 < j) :
    8*((∑ i ∈ range j, amountIn k j i f)+amountOut k j f) ≤ reserve k j f := by
  have h1 := sum_le_sum (s:=range (k+1)) fun _ hb => raw_le safe hk hj (mem_range.mp hb)
  have he := sum_le_sum (s:=strip k j) fun _ hx =>
    movement safe hk (mem_filter.mp hx).2 (by omega) hl
  have hm : (∑ x ∈ strip k j, magnitude k j f x) = variance k j f := by
    simp_rw [← contrast_abs safe.sign]
    exact contrast_tally safe.sign j k
  have hh : (∑ b ∈ range (k+1), raw k j f b) ≤
      8*∑ x ∈ strip k j, magnitude k j f x*Center.count k f x := by
    rw [strip,cells, mul_sum]
    exact h1
  have hi : (∑ x ∈ strip k j, ∑ i ∈ range j, incoming k j i f x) =
      ∑ i ∈ range j, amountIn k j i f := sum_comm
  have hz : bracket k (test k j f) (zsum k f) =
      ∑ x ∈ strip k j, contrast k j f x*readings k j f x := by
    rw [read_by_site hk (by omega)]
    simp only [readings,zsum,ray,← mul_sum]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hm,hi] at he
  rw [reserve,reading,hz,amountOut]
  linarith only [he,hh]

#print axioms reserve_lower

end Erdos176.Layers
