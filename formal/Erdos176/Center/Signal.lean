import Erdos176.Center.Neighbor
import Erdos176.Center.Squares

/-! The centered sum of initial readings has a positive lower bound in terms of the column variance. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {i j b : ℕ}

lemma pair_total (safe : Safe (k^2) k f) (hk : 1 ≤ k) (j : ℕ) (hb : b<k+1) :
    spread k j f b ≤ 2*(∑ r ∈ range (height k j), count k f (cell k j b r)) := by
  let G (r t : ℕ) := gain k f (cell k j b r) ((t:ℤ)-r)
  let S := range (height k j)
  have he (r : ℕ) (hr : r ∈ S) :
      (∑ t ∈ S, G r t) ≤ count k f (cell k j b r) :=
    cell_sum hk hb (mem_range.mp hr) _ (fun d hd =>
      gain_nonneg safe hk (core_in (cell_core hb (mem_range.mp hr))) hd)
  have hp (r : ℕ) (hr : r ∈ S) (t : ℕ) (ht : t ∈ S) :
      1-atIdx f (cell k j b r)*atIdx f (cell k j b t) ≤ G r t+G t r := by
    have hh := pair_gain safe hk (core_in (cell_core hb (mem_range.mp hr)))
      (core_in (cell_core hb (mem_range.mp ht))) (cells_step j b r t k)
    rw [neg_sub] at hh
    exact hh
  have hh := sum_le_sum (s:=S) (fun r hr => sum_le_sum (s:=S) (hp r hr))
  have hz : (∑ r ∈ S, ∑ t ∈ S, G t r) = ∑ r ∈ S, ∑ t ∈ S, G r t := sum_comm
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum,
    ← sum_mul,hz] at hh
  rw [show S.card=height k j from card_range _] at hh
  have hx := sum_le_sum he
  unfold S at hh hx
  unfold spread column
  linarith only [hh,hx]

lemma bias_bound (s T U A p : ℤ)
    (hs : |T| ≤s) (ha : s^2-T^2≤2*U)
    (hu : (s-|T|)*U+|T| *(s-|T|)*(s-p+|T|) ≤ A)
    (w : ℤ) (hw : (8*p+w)^2 ≤ 128*p*s) :
    w*(s^2-T^2) ≤ 8*A := by
  have hx := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hw)
  have hy := mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (8*(s+|T|-p)-w))
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs)
  rw [← sq_abs T] at h1 ⊢
  linarith only [hu,h1,hx,hy]

lemma bias_sum (safe : Safe (k^2) k f) (hk : 1 ≤ k) (j : ℕ) (hb : b<k+1) :
    ((height k j:ℤ)-|column k j f b|)*(∑ r ∈ range (height k j), count k f (cell k j b r))+
      |column k j f b| *(height k j-|column k j f b|:ℤ)*
      (height k j-((k:ℤ)+1)+|column k j f b|:ℤ)
      ≤ ∑ r ∈ range (height k j), magnitude k j f (cell k j b r)*count k f (cell k j b r) := by
  let V := column k j f b
  let s := (height k j:ℤ)
  let p := (k:ℤ)+1
  let X (r : ℕ) := atIdx f (cell k j b r)
  have he (r : ℕ) (hr : r ∈ range (height k j)) :
      (s-|V|)*count k f (cell k j b r)+(|V|-X r*V)*(s-p+|V|) ≤
        magnitude k j f (cell k j b r)*count k f (cell k j b r) := by
    have hh : s-p-X r*V ≤ count k f (cell k j b r) := count_row safe hk hb (mem_range.mp hr)
    have hX : X r=1 ∨ X r= -1 := safe.sign _
    have hp : 0 ≤ |V|-X r*V := by
      rcases hX with h|h <;> rw [h] <;> linarith [le_abs_self V,neg_le_abs V]
    have hz : (|V|-X r*V)*(s-p+|V|)=(|V|-X r*V)*(s-p-X r*V) := by
      rcases hX with h|h <;> rw [h] <;> linarith only [sq_abs V]
    rw [magnitude,cell_index hb]
    change _ ≤ (s-X r*V)*count k f (cell k j b r)
    linarith only [hz,mul_le_mul_of_nonneg_left hh hp]
  have hh := sum_le_sum he
  have hs : (∑ r ∈ range (height k j), X r)=V := rfl
  simp only [sum_add_distrib,← mul_sum,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_range,hs] at hh
  change (s-|V|)*_+|V| *(s-|V|)*(s-p+|V|) ≤ _
  change (s-|V|)*_+(s*|V|-V*V)*(s-p+|V|) ≤ _ at hh
  rw [show s*|V|-V*V=|V| *(s-|V|) by linarith only [sq_abs V]] at hh
  exact hh

end Erdos176.Center
