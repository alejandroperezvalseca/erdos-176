import Erdos176.Grid.Sector
import Erdos176.Cycle.Selection

/-! Group the failed tests by the first doubling at which the prediction changes. -/
namespace Erdos176.Grid
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


def initial [NeZero p] (w : ZMod p → ℤ) := univ.filter (fun d => ¬allowed w d)
def later [NeZero p] (w : ZMod p → ℤ) := univ.filter (fun d => allowed w d ∧ ¬allowed w (step2 d))

def mult (p t : ℕ) (d : ZMod p) := (t:ZMod p)*d

variable [NeZero p] {h : ℕ} {w : ZMod p → ℤ} {S : Finset (ZMod p)}

lemma initial_sep (hp : p=2*h) (hw : binary w) (ha : anti w h) :
    separate (initial w) h := by
  intro d hd he
  exact (mem_filter.mp he).2 ((opp_iff hw ha hp d).mpr (mem_filter.mp hd).2)

lemma later_sep (hp : p=2*h) (hw : binary w) (ha : anti w h) :
    separate (later w) h := by
  intro d hd he
  exact (opp_iff hw ha hp d).mp (mem_filter.mp he).2.1 (mem_filter.mp hd).2.1

lemma double_injective (hp : p=2*h) (hs : separate S h) :
    Set.InjOn (mult p 2) (S : Set (ZMod p)) := by
  intro a ha b hb he
  have hh : step2 a = step2 b := by simpa [mult,step2,two_mul] using he
  rcases two_preimages hp _ _ hh with hg|hg
  · exact hg
  · exact (hs b hb (hg ▸ ha)).elim

omit [NeZero p] in
lemma times_one (p : ℕ) : mult p 1 = id := by
  ext x
  simp [mult]

omit [NeZero p] in
lemma times_two (p : ℕ) : mult p 2 = step2 := by
  ext x
  simp [mult,step2,two_mul]

omit [NeZero p] in
lemma times_four (p : ℕ) : mult p 4 = mult p 2 ∘ mult p 2 := by
  ext x
  simp only [Function.comp_apply,mult]
  push_cast
  ring

lemma four_injective (hp : p=2*h) (hw : binary w) (ha : anti w h) :
    Set.InjOn (mult p 4) (later w : Set (ZMod p)) := by
  rw [times_four]
  have hv : ∀ a ∈ later w, mult p 2 a ∈ initial w := by
    intro a h
    rw [times_two]
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
  intro a ha' b hb' he
  apply double_injective hp (later_sep hp hw ha) ha' hb'
  exact double_injective hp (initial_sep hp hw ha) (hv a ha') (hv b hb') he

omit [NeZero p] in
lemma triple_injective (hc : Nat.Coprime 3 p) : Function.Injective (mult p 3) := by
  intro a b he
  have h3 := ZMod.coe_mul_inv_eq_one 3 hc
  unfold mult at he
  calc
    a = ((3:ℕ):ZMod p)⁻¹*(((3:ℕ):ZMod p)*a) := by
      rw [← mul_assoc,mul_comm _ ((3:ℕ):ZMod p),h3,one_mul]
    _ = b := by rw [he,← mul_assoc,mul_comm _ ((3:ℕ):ZMod p),h3,one_mul]

omit [NeZero p] in
lemma triple_sep (hp : p=2*h) (hs : separate S h) (hc : Nat.Coprime 3 p) :
    separate (S.image (mult p 3)) h := by
  intro a ha hb
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
  obtain ⟨e,he,eq⟩ := mem_image.mp hb
  have hh : mult p 3 (d+(h:ZMod p)) = mult p 3 d+h := by
    unfold mult
    push_cast
    calc
      _ = 3*d+h+((h:ZMod p)+h) := by ring
      _ = _ := by rw [double_h h hp,add_zero]
  rw [← hh] at eq
  exact hs d hd ((triple_injective hc eq) ▸ he)

lemma even_sep (hp : p=2*h) (hh : h%2=1) (S : Finset (ZMod p))
    (t : ℕ) (ht : t=2 ∨ t=4) : separate (S.image (mult p t)) h := by
  intro a ha hb
  obtain ⟨d,_,rfl⟩ := mem_image.mp ha
  obtain ⟨e,_,eq⟩ := mem_image.mp hb
  have he : ((t*e.val:ℕ):ZMod p) = ((t*d.val+h:ℕ):ZMod p) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    exact eq
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd.mp (ZMod.natCast_eq_natCast_iff _ _ _ |>.mp he))
  have hk : (2:ℤ) ∣ (p:ℤ)*r := by
    rw [hp,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact dvd_mul_right _ _
  rw [← hr] at hk
  rcases ht with rfl|rfl <;> push_cast at hk <;> omega


end Erdos176.Grid
