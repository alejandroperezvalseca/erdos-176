import Erdos176.Cycle.Sites
import Erdos176.Cycle.Hits

/-! A sign at the first discrepancy selects a unique preimage of a doubled residue. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable {i j u v t h : ℕ} {late : Bool}

lemma site_from_step (hi : deep k i) (hj : j<k) (hu : deep k u) (hv : v<k)
    (ht : valid late t)
    (hx : pos k i j (place k t late) = pos k u v (place k t late))
    (he : (i:ZMod (k+1))-j = (u:ZMod (k+1))-v) : i=u ∧ j=v := by
  apply site_eq hi hj hu hv ht hx
  have hc : (((i:ℤ)-j : ℤ):ZMod (k+1)) = (((u:ℤ)-v : ℤ):ZMod (k+1)) := by
    push_cast
    exact he
  obtain ⟨r,hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc
  push_cast at hr
  have hn : (k:ℤ)+1 ≠ 0 := by omega
  have hh : ((if late then i else j:ℕ):ZMod t) = ((if late then u else v:ℕ):ZMod t) := by
    have ea : ((if late then i else j:ℕ):ℤ)-((if late then u else v:ℕ):ℤ)=(t:ℤ)*r := by
      apply mul_left_cancel₀ hn
      cases late <;> simp only [pos,place,Bool.false_eq_true,if_false,if_true] at hx ⊢ <;>
        push_cast at hx <;> linarith only [hx,congrArg (fun z : ℤ => t*z) hr]
    have ec := congrArg (fun z : ℤ => (z:ZMod t)) ea
    simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,zero_mul,sub_eq_zero] at ec
    exact ec
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hh

lemma same_residue (hk : 5 ≤ k) (hi : active k i j) (hj : j<k) (ht : valid late t) :
    ((pos k i j (place k t late)).toNat : ZMod (k+1)) =
      (t:ZMod (k+1))*(i-j) := by
  have hh := (site_range hk hi hj ht).1
  have h0 : (k : ZMod (k+1))+1=0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using ZMod.natCast_self (k+1)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hh]
  unfold pos place
  cases late <;> simp only [Bool.false_eq_true,if_false,if_true] <;> push_cast <;>
    rw [h0] <;> ring

def selected (w : ZMod p → ℤ) (late : Bool) (t : ℕ) (d : ZMod p) (x : ℤ) : Prop :=
  if t=2 then w d = (if late then w (step2 d) else x)
  else if t=4 then allowed w d ∧ w (step2 d) = x
  else True

instance (w : ZMod p → ℤ) (late : Bool) (t : ℕ) (d : ZMod p) (x : ℤ) :
    Decidable (selected w late t d x) := by
  unfold selected
  infer_instance

variable [NeZero p] {w : ZMod p → ℤ} {d e : ZMod p}

lemma double_unique (hp : p=2*h) (hw : binary w) (ha : anti w h)
    (he : step2 d=step2 e) (hs : w d=w e) : d=e := by
  rcases two_preimages hp d e he with g|g
  · exact g
  · rw [g,ha] at hs
    rcases hw e with h1|h1 <;> omega

lemma selected_unique (hp : p=2*h) (hw : binary w) (ha : anti w h)
    (hc : Nat.Coprime 3 p) (ht : valid late t)
    (he : (t:ZMod p)*d=t*e) (x : ℤ)
    (hd : selected w late t d x) (hu : selected w late t e x) : d=e := by
  have hcase : t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by unfold valid at ht; omega
  rcases hcase with rfl|rfl|rfl|rfl
  · simpa using he
  · have eq : step2 d=step2 e := by simpa [step2,two_mul] using he
    apply double_unique hp hw ha eq
    simp only [selected,if_true,eq] at hd hu
    exact hd.trans hu.symm
  · have h3 := ZMod.coe_mul_inv_eq_one 3 hc
    calc
      d = ((3:ℕ):ZMod p)⁻¹*(((3:ℕ):ZMod p)*d) := by rw [← mul_assoc,mul_comm _ ((3:ℕ):ZMod p),h3,one_mul]
      _ = e := by rw [he,← mul_assoc,mul_comm _ ((3:ℕ):ZMod p),h3,one_mul]
  · have eq : step2 (step2 d)=step2 (step2 e) := by
      have hx (a : ZMod p) : step2 (step2 a) = ((4:ℕ):ZMod p) * a := by
        unfold step2; push_cast; ring
      rwa [hx,hx]
    simp only [selected,show (4:ℕ)≠2 by decide,if_false,if_true] at hd hu
    have e2 := double_unique hp hw ha eq (hd.2.trans hu.2.symm)
    apply double_unique hp hw ha e2
    exact hd.1.trans ((congrArg w e2).trans hu.1.symm)


end Erdos176.Cycle
