import Erdos176.Cycle.Selection
import Erdos176.Cycle.Clean

/-! Each of the seven positions costs at most the number of discrepancies. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


def relevant (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (late : Bool) (t i j : ℕ) :=
  active k i j ∧ selected w late t ((i:ZMod (k+1))-j) (path k f i j (place k t late))

instance (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (late : Bool) (t i j : ℕ) :
    Decidable (relevant k w f late t i j) := by
  unfold relevant
  infer_instance

def charge (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ)
    (late : Bool) (t i j : ℕ) : ℤ :=
  if relevant k w f late t i j then discrepancy w f (pos k i j (place k t late)).toNat else 0

def firstCost (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (i j : ℕ) :=
  charge k w f false 1 i j + charge k w f true 1 i j + charge k w f false 2 i j

def restCost (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (i j : ℕ) :=
  charge k w f true 2 i j + charge k w f false 3 i j +
    charge k w f true 3 i j + charge k w f false 4 i j

variable (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ)

lemma charge_nonneg (late : Bool) (t i j : ℕ) : 0 ≤ charge k w f late t i j := by
  unfold charge
  split
  · exact (gap_bounds _ _).1
  · exact le_rfl

lemma first_nonneg (i j : ℕ) : 0 ≤ firstCost k w f i j := by
  unfold firstCost
  repeat' first | apply add_nonneg | apply charge_nonneg

lemma rest_nonneg (i j : ℕ) : 0 ≤ restCost k w f i j := by
  unfold restCost
  repeat' first | apply add_nonneg | apply charge_nonneg

variable {h : ℕ} (hp : k+1=2*h) (hw : binary w) (ha : anti w h)
  (hc : Nat.Coprime 3 (k+1)) (hk : 5 ≤ k)
include hp hw ha hc hk

lemma charge_limit (late : Bool) (t : ℕ) (ht : valid late t) :
    (∑ i ∈ range k, ∑ j ∈ range k, charge k w f late t i j) ≤ distance k w f := by
  let src := (range k ×ˢ range k).filter (fun x => relevant k w f late t x.1 x.2)
  let F (x : ℕ × ℕ) := (pos k x.1 x.2 (place k t late)).toNat
  have hm (x) (hx : x ∈ src) :
      active k x.1 x.2 ∧ x.2 < k ∧ 0 ≤ pos k x.1 x.2 (place k t late) ∧
        pos k x.1 x.2 (place k t late) < ((k:ℤ)-1)*(k+1) ∧
        selected w late t ((x.1:ZMod (k+1))-x.2) (f (F x)) := by
    simp only [src,mem_filter,mem_product,mem_range,relevant] at hx
    have hh := site_range hk hx.2.1 hx.1.2 ht
    exact ⟨hx.2.1,hx.1.2,hh.1,hh.2,hx.2.2⟩
  have hinj : Set.InjOn F (src : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    have ax := hm x hx
    have ay := hm y hy
    have ez := congrArg (fun z : ℕ => (z:ZMod (k+1))) he
    dsimp only [F] at ez
    rw [same_residue hk ax.1 ax.2.1 ht,same_residue hk ay.1 ay.2.1 ht] at ez
    have hh := ax.2.2.2.2
    rw [he] at hh
    have hr := selected_unique hp hw ha hc ht ez _ hh ay.2.2.2.2
    unfold F at he
    have he' : pos k x.1 x.2 (place k t late) = pos k y.1 y.2 (place k t late) := by omega
    obtain ⟨h1,h2⟩ := site_from_step ax.1.1 ax.2.1 ay.1.1 ay.2.1 ht he' hr
    exact Prod.ext h1 h2
  have hmap (x) (hx : x ∈ src) : F x ∈ range ((k-1)*(k+1)) := by
    have e := hm x hx
    rw [mem_range]
    unfold F
    have hcast : (((k-1)*(k+1):ℕ):ℤ)=((k:ℤ)-1)*(k+1) := by
      rw [Nat.cast_mul,Nat.cast_sub (show 1≤k by omega),Nat.cast_add,Nat.cast_one]
    omega
  have h := partial_sum src _ F (discrepancy w f) hinj hmap (fun _ => (gap_bounds _ _).1)
  unfold src at h
  rw [sum_filter,sum_product] at h
  exact h

lemma joint_cost :
    (∑ i ∈ range k, ∑ j ∈ range k, (3*firstCost k w f i j + restCost k w f i j))
      ≤ 13*distance k w f := by
  have H := charge_limit w f hp hw ha hc hk
  simp only [firstCost,restCost,sum_add_distrib,← mul_sum]
  linarith only [H false 1 (by unfold valid;decide), H true 1 (by unfold valid;decide),
    H false 2 (by unfold valid;decide), H true 2 (by unfold valid;decide),
    H false 3 (by unfold valid;decide), H true 3 (by unfold valid;decide),
    H false 4 (by unfold valid;decide)]


end Erdos176.Cycle
