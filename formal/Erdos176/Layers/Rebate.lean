import Erdos176.Layers.Reading
import Erdos176.Layers.Departures
import Erdos176.Layers.Arrivals

/-! Every absent step saves at least the minimum magnitude of its column. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Mirror
variable {c e : ℤ} {l t a : ℕ}

lemma weight_le {N : ℕ → ℕ} (hs : Period.Signs f) (hb : b<k+1)
    (hu : ∀ t<height k a, N t ≤ i) (hh : (∑ t ∈ range (height k a), N t) ≤ L) :
    (∑ t ∈ range (height k a), (N t:ℤ)*magnitude k a f (Center.cell k a b t)) ≤
      (i:ℤ)*spread k a f b-max 0 ((i:ℤ)*height k a-L)*((height k a:ℤ)-|column k a f b|) := by
  let m := (height k a:ℤ)-|column k a f b|
  have hm : 0 ≤ m := sub_nonneg.mpr (column_bound hs k a b)
  have he (t : ℕ) (ht : t ∈ range (height k a)) :
      ((i:ℤ)-N t)*m ≤ (i:ℤ)*magnitude k a f (Center.cell k a b t)-
        (N t:ℤ)*magnitude k a f (Center.cell k a b t) := by
    rw [← sub_mul]
    have hn := hu t (mem_range.mp ht)
    apply mul_le_mul_of_nonneg_left _ (by omega)
    rw [magnitude,cell_index hb]
    unfold m
    rcases at_sign hs (Center.cell k a b t) with h|h <;> rw [h] <;>
      linarith only [le_abs_self (column k a f b),neg_le_abs (column k a f b)]
  have he' := sum_le_sum he
  rw [← sum_mul,sum_sub_distrib,sum_sub_distrib,← mul_sum,mag_sum a f hb,
    sum_const,nsmul_eq_mul,card_range] at he'
  have hn := sum_le_sum (s:=range (height k a)) fun _ ht => hu _ (mem_range.mp ht)
  rw [sum_const,smul_eq_mul,card_range] at hn
  have hc : max 0 ((i:ℤ)*height k a-L) ≤
      (height k a:ℤ)*i-(∑ t ∈ range (height k a), (N t:ℤ)) := by
    rw [← Nat.cast_sum,mul_comm (height k a:ℤ)]
    rw [Nat.mul_comm] at hn
    omega
  have hx := mul_le_mul_of_nonneg_right hc hm
  unfold m at he' hx
  linarith only [he',hx]

lemma lost_le (hs : Period.Signs f) (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1)
    (hl : 0 < i) (hb : b<k+1) :
    (∑ t ∈ range (height k j), ((leaves k i j (Center.cell k j b t)).card:ℤ)*
      magnitude k j f (Center.cell k j b t)) ≤
    (i:ℤ)*spread k j f b-lost k i j*((height k j:ℤ)-|column k j f b|) := by
  refine weight_le hs hb ?_ (leaves_count hi hj hl hb)
  intro t ht
  exact (card_leaves hi hj (cell_core hb ht)).trans (by unfold rim;omega)

lemma extra_le (hs : Period.Signs f) (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1)
    (hl : 0 < i) (hb : b<k+1) :
    (∑ t ∈ range (height k i), ((Restore.validExtra k i j (Center.cell k i b t)).card:ℤ)*
      magnitude k i f (Center.cell k i b t)) ≤
    (i:ℤ)*spread k i f b-extra k i j*((height k i:ℤ)-|column k i f b|) :=
  weight_le hs hb (fun _ _ => Restore.count_extra hi hj _) (extra_count hi hj hl hb)

end Erdos176.Layers
