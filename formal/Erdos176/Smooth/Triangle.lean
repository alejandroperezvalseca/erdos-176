import Erdos176.Smooth.Missing

/-! Sum the two end losses over the strip and keep the integer floor of the resulting bound. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def strip (k j : ℕ) := (square k).filter (fun x => core k j x)
def shortage (k j : ℕ) : ℤ :=
  (edgeLength k j:ℤ)*((edgeLength k j:ℤ)+1)/((j:ℤ)+1)

lemma misses_le (hk : 1 ≤ k) (hx : core k j x) :
    ((j:ℤ)+1)*((misses k j x).card:ℤ) ≤
      endCost (edgeLength k j) ((j:ℤ)*(k+1)) x+
      endCost (edgeLength k j) ((j:ℤ)*(k+1)) (reflect k x) := by
  let S := (used k x).filter (fun d => x < ((j:ℤ)+1)*d)
  let T := (used k x).filter (fun d => reflect k x < ((j:ℤ)+1)*(-d))
  have hs : misses k j x ⊆ S ∪ T := by
    intro d hd
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hd
    simp only [early,mem_filter,hu,true_and,core,Nat.cast_zero,sub_zero,zero_mul] at hn
    simp only [S,T,mem_union,mem_filter,hu,true_and,reflect,mul_neg]
    rw [show ((k:ℤ)-1)*(k+1)=(k:ℤ)^2-1 by ring] at hn
    omega
  have hc : ((misses k j x).card:ℤ) ≤ S.card+(T.card:ℤ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le S T)
  have hl := one_side (k:=k) (x:=x) (z:=x) (g:=id) j Function.injective_id
    (fun _ hd => (step_bounds hk hx hd).2)
  have hr := one_side (k:=k) (x:=x) (z:=reflect k x) (g:=fun t => -t) j neg_injective
    (fun _ hd => by dsimp only;have := (step_bounds hk hx hd).1;omega)
  apply (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (j:ℤ)+1)).trans
  rw [mul_add]
  exact add_le_add hl hr

theorem bad_total (hk : 1 ≤ k) (j : ℕ) :
    (∑ x ∈ strip k j, ((misses k j x).card:ℤ)) ≤ shortage k j := by
  have hl := tri (strip k j) (edgeLength k j) (b:=(j:ℤ)*(k+1))
    (F:=id) Function.injective_id.injOn (fun _ h => (mem_filter.mp h).2.1)
  have hi : Function.Injective (reflect k) := by
    intro a b h
    unfold reflect at h
    omega
  have hr := tri (strip k j) (edgeLength k j) (b:=(j:ℤ)*(k+1)) hi.injOn
    (fun x h => by
      have hh := (mem_filter.mp h).2.2
      unfold reflect
      have hu : x+1 ≤ ((k:ℤ)-1-j)*(k+1) := by omega
      linarith only [hu])
  have he := sum_le_sum (s:=strip k j) (fun _ h => misses_le hk (mem_filter.mp h).2)
  rw [← mul_sum,sum_add_distrib] at he
  rw [shortage,Int.le_ediv_iff_mul_le (by omega : (0:ℤ)<j+1),mul_comm]
  dsimp only [id] at hl
  linarith only [he,hl,hr]

end Erdos176.Smooth
