import Erdos176.Grid.Rules
import Erdos176.Cycle.Clean

/-! A role may depend on the step residue. Its contribution is bounded by the errors on its image. -/
namespace Erdos176.Grid
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


def diff (k i j : ℕ) := (i:ZMod (k+1))-j
def role (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ)
    (S : Finset (ZMod (k+1))) (t : ℕ) (l : ZMod (k+1) → Bool) (i j : ℕ) : ℤ :=
  if diff k i j ∈ S then Cycle.cost k w f (l (diff k i j)) t i j else 0

variable (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (S : Finset (ZMod (k+1)))
    (t : ℕ) (l : ZMod (k+1) → Bool)

lemma role_nonneg (i j : ℕ) : 0 ≤ role k w f S t l i j := by
  unfold role
  split
  · exact Cycle.cost_nonneg _ _ _ _ _ _
  · exact le_rfl

lemma role_limit (hk : 5 ≤ k) (ht : ∀ d, valid (l d) t)
    (hi : Set.InjOn (mult (k+1) t) (S : Set (ZMod (k+1)))) :
    (∑ i ∈ range k, ∑ j ∈ range k, role k w f S t l i j) ≤
      expenditure k w f (S.image (mult (k+1) t)) := by
  let src := (range k ×ˢ range k).filter (fun x => diff k x.1 x.2 ∈ S ∧ active k x.1 x.2)
  let dst := (range ((k-1)*(k+1))).filter
    (fun x : ℕ => (x:ZMod (k+1)) ∈ S.image (mult (k+1) t))
  let a (x : ℕ × ℕ) := l (diff k x.1 x.2)
  let F (x : ℕ × ℕ) := (pos k x.1 x.2 (place k t (a x))).toNat
  have hm (x) (hx : x ∈ src) :
      active k x.1 x.2 ∧ x.2 < k ∧ diff k x.1 x.2 ∈ S ∧
        0 ≤ pos k x.1 x.2 (place k t (a x)) ∧
        pos k x.1 x.2 (place k t (a x)) < ((k:ℤ)-1)*(k+1) := by
    simp only [src,mem_filter,mem_product,mem_range] at hx
    exact ⟨hx.2.2,hx.1.2,hx.2.1,site_range hk hx.2.2 hx.1.2 (ht _)⟩
  have hr (x) (hx : x ∈ src) :
      (F x:ZMod (k+1)) = mult (k+1) t (diff k x.1 x.2) :=
    same_residue hk (hm x hx).1 (hm x hx).2.1 (ht _)
  have hinj : Set.InjOn F (src : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    have ax := hm x hx
    have ay := hm y hy
    have ez := congrArg (fun z : ℕ => (z:ZMod (k+1))) he
    dsimp only at ez
    rw [hr x hx,hr y hy] at ez
    have hd := hi ax.2.2.1 ay.2.2.1 ez
    have hh : a x=a y := congrArg l hd
    unfold F at he
    have hn := ax.2.2.2.1
    rw [hh] at he hn
    have he' : pos k x.1 x.2 (place k t (a y))=pos k y.1 y.2 (place k t (a y)) := by omega
    obtain ⟨h1,h2⟩ := site_from_step ax.1.1 ax.2.1 ay.1.1 ay.2.1 (ht _) he' hd
    exact Prod.ext h1 h2
  have hmap (x) (hx : x ∈ src) : F x ∈ dst := by
    have e := hm x hx
    refine mem_filter.mpr ⟨mem_range.mpr ?_,mem_image.mpr ⟨_,e.2.2.1,(hr x hx).symm⟩⟩
    unfold F
    have hcast : (((k-1)*(k+1):ℕ):ℤ)=((k:ℤ)-1)*(k+1) := by
      rw [Nat.cast_mul,Nat.cast_sub (show 1≤k by omega),Nat.cast_add,Nat.cast_one]
    omega
  have h := partial_sum src dst F (discrepancy w f) hinj hmap (fun _ => (gap_bounds _ _).1)
  unfold src at h
  rw [sum_filter,sum_product] at h
  apply le_trans _ h
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  simp only [role,Cycle.cost,F,a]
  by_cases hd : diff k i j ∈ S <;> by_cases he : active k i j <;> simp [hd,he]


end Erdos176.Grid
