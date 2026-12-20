import Erdos176.Cycle.Sites
import Erdos176.Cycle.Hits
import Erdos176.Cycle.Approx

/-! A discrepant position affects at most sixteen ordered pairs, counting the seven possible roles. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

def cost (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ)
    (late : Bool) (t i j : ℕ) : ℤ :=
  if active k i j then discrepancy w f (pos k i j (place k t late)).toNat else 0

def bad (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (i j : ℕ) :=
  cost k w f false 1 i j + cost k w f false 2 i j +
  cost k w f false 3 i j + cost k w f false 4 i j +
  cost k w f true 1 i j + cost k w f true 2 i j + cost k w f true 3 i j

variable (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ)

lemma cost_nonneg (late : Bool) (t i j : ℕ) : 0 ≤ cost k w f late t i j := by
  unfold cost
  split
  · exact (gap_bounds _ _).1
  · exact le_rfl

lemma bad_nonneg (i j : ℕ) : 0 ≤ bad k w f i j := by
  unfold bad
  repeat' first | apply add_nonneg | apply cost_nonneg

lemma cost_limit (hk : 5 ≤ k) (late : Bool) (t : ℕ) (ht : valid late t) :
    (∑ i ∈ range k, ∑ j ∈ range k, cost k w f late t i j) ≤ t*distance k w f := by
  let src := (range k ×ˢ range k).filter (fun x => active k x.1 x.2)
  let dst := range ((k-1)*(k+1)) ×ˢ range t
  let F (x : ℕ × ℕ) := ((pos k x.1 x.2 (place k t late)).toNat, tag late t x.1 x.2)
  let g (y : ℕ × ℕ) := discrepancy w f y.1
  have hm (x) (hx : x ∈ src) :
      active k x.1 x.2 ∧ x.2 < k ∧ 0 ≤ pos k x.1 x.2 (place k t late) ∧
        pos k x.1 x.2 (place k t late) < ((k:ℤ)-1)*(k+1) := by
    simp only [src,mem_filter,mem_product,mem_range] at hx
    exact ⟨hx.2,hx.1.2,site_range hk hx.2 hx.1.2 ht⟩
  have hinj : Set.InjOn F (src : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    have ax := hm x hx
    have ay := hm y hy
    simp only [F,Prod.mk.injEq] at he
    have he' : pos k x.1 x.2 (place k t late) = pos k y.1 y.2 (place k t late) := by omega
    obtain ⟨h1,h2⟩ := site_eq ax.1.1 ax.2.1 ay.1.1 ay.2.1 ht he' he.2
    exact Prod.ext h1 h2
  have hmap (x) (hx : x ∈ src) : F x ∈ dst := by
    have e := hm x hx
    simp only [dst, F,mem_product,mem_range]
    refine ⟨?_,Nat.mod_lt _ ht.1⟩
    have hcast : (((k-1)*(k+1):ℕ):ℤ)=((k:ℤ)-1)*(k+1) := by
      rw [Nat.cast_mul,Nat.cast_sub (show 1≤k by omega),Nat.cast_add,Nat.cast_one]
    omega
  have h := partial_sum src dst F g hinj hmap (fun _ => (gap_bounds _ _).1)
  unfold src dst at h
  rw [sum_filter,sum_product,sum_product] at h
  simpa only [g,F,sum_const,card_range,nsmul_eq_mul,← mul_sum,distance,cost] using h

lemma bad_limit (hk : 5 ≤ k) :
    (∑ i ∈ range k, ∑ j ∈ range k, bad k w f i j) ≤ 16*distance k w f := by
  have h := cost_limit w f hk
  simp only [bad,sum_add_distrib]
  have h1 := h false 1 (by unfold valid;decide)
  have h2 := h false 2 (by unfold valid;decide)
  have h3 := h false 3 (by unfold valid;decide)
  have h4 := h false 4 (by unfold valid;decide)
  have h5 := h true 1 (by unfold valid;decide)
  have h6 := h true 2 (by unfold valid;decide)
  have h7 := h true 3 (by unfold valid;decide)
  push_cast at h1 h2 h3 h4 h5 h6 h7
  linarith only [h1,h2,h3,h4,h5,h6,h7]

end Erdos176.Cycle
