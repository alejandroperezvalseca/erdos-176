import Erdos176.Cycle.Cyclic

/-! Doubling is injective on the allowed shifts, which occupy half of the cycle. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

variable [NeZero p] {h : ℕ} {w : ZMod p → ℤ}

lemma two_preimages (hp : p=2*h) (u v : ZMod p) (e : step2 u = step2 v) :
    u = v ∨ u = v+(h:ZMod p) := by
  let z := u-v
  have he : z+z=0 := by
    change u-v+(u-v)=0
    rw [sub_add_sub_comm,sub_eq_zero]
    exact e
  have hz : z.val+z.val=0 ∨ z.val+z.val=p := by
    have lt := ZMod.val_lt z
    have hh := congrArg ZMod.val he
    rw [ZMod.val_add, ZMod.val_zero] at hh
    by_cases hlt : z.val+z.val<p
    · rw [Nat.mod_eq_of_lt hlt] at hh
      exact Or.inl hh
    · rw [Nat.mod_eq_sub_mod (by omega : p ≤ z.val+z.val),Nat.mod_eq_of_lt (by omega)] at hh
      omega
  have h1 := ZMod.natCast_zmod_val z
  rcases hz with hh|hh
  · rw [show z.val=0 by omega,Nat.cast_zero] at h1
    exact Or.inl (sub_eq_zero.mp h1.symm)
  · rw [show z.val=h by omega] at h1
    right
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp h1.symm

def firstSet (w : ZMod p → ℤ) := univ.filter (allowed w)
def goodSet (w : ZMod p → ℤ) := univ.filter (passes w)

lemma first_size (hp : p=2*h) (hw : binary w) (ha : anti w h) :
    2*((firstSet w).card:ℤ) = p := by
  let g (d : ZMod p) := if allowed w d then (1:ℤ) else 0
  have he : (∑ d, g d) = ((firstSet w).card:ℤ) := by
    simp only [g,sum_boole,firstSet]
  have hs : (∑ d : ZMod p, g (d+(h:ZMod p))) = (∑ d, g d) :=
    Fintype.sum_equiv (Equiv.addRight (h:ZMod p)) _ _ (by intro; rfl)
  have hc (d : ZMod p) : g d + g (d+(h:ZMod p)) = 1 := by
    unfold g
    simp only [opp_iff hw ha hp]
    by_cases h1 : allowed w d <;> simp [h1]
  rw [← he,two_mul]
  conv => lhs; rhs; rw [← hs]
  rw [← sum_add_distrib]
  simp only [hc,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]

lemma step_inj (hp : p=2*h) (hw : binary w) (ha : anti w h) :
    Set.InjOn step2 (goodSet w : Set (ZMod p)) := by
  intro u hu v hv e
  have h1 : allowed w u := (mem_filter.mp hu).2.1
  have h2 : allowed w v := (mem_filter.mp hv).2.1
  rcases two_preimages hp u v e with eh|eh
  · exact eh
  · rw [eh] at h1
    exact ((opp_iff hw ha hp v).mp h1 h2).elim

lemma good_sub (w : ZMod p → ℤ) : goodSet w ⊆ firstSet w := by
  intro d hd
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hd).2.1⟩

lemma double_sub (w : ZMod p → ℤ) : (goodSet w).image step2 ⊆ firstSet w := by
  intro d hd
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.2⟩

end Erdos176.Cycle
