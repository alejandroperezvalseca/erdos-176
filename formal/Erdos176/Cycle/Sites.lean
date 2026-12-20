import Erdos176.Cycle.Run

/-! A position and a residue modulo t determine the original pair of indices. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

def place (k t : ℕ) (late : Bool) := if late then k+1+t else t

def tag (late : Bool) (t i j : ℕ) := (if late then i else j) % t

def active (k i j : ℕ) := deep k i ∧ i≠j
instance (k i j : ℕ) : Decidable (active k i j) := by unfold active; infer_instance

def valid (late : Bool) (t : ℕ) := 0<t ∧ t≤4 ∧ (late=true → t≤3)

variable {i j u v t : ℕ} {late : Bool}

lemma site_range (hk : 5 ≤ k) (hi : active k i j) (hj : j<k) (ht : valid late t) :
    0 ≤ pos k i j (place k t late) ∧
    pos k i j (place k t late) < ((k:ℤ)-1)*(k+1) := by
  rcases hi with ⟨h,hne⟩
  rcases ht with ⟨h1,h2,h3⟩
  cases late
  · exact pos_middle (by unfold deep at h; omega) hj hne h1 (show t ≤ k by omega)
  · exact pos_forward h hj (h3 rfl)

lemma site_eq (hi : deep k i) (hj : j<k) (hu : deep k u) (hv : v<k)
    (ht : valid late t)
    (hx : pos k i j (place k t late)=pos k u v (place k t late))
    (he : tag late t i j=tag late t u v) : i=u ∧ j=v := by
  rcases ht with ⟨ht1,ht2,ht3⟩
  have h1 : (1:ℤ) ≤ t := by omega
  have h2 : (t:ℤ) ≤ 4 := by omega
  have hi1 : (3:ℤ) ≤ i := by unfold deep at hi; omega
  have hi2 : (i:ℤ)+4 ≤ k := by unfold deep at hi; omega
  have hu1 : (3:ℤ) ≤ u := by unfold deep at hu; omega
  have hu2 : (u:ℤ)+4 ≤ k := by unfold deep at hu; omega
  have hj1 : (j:ℤ)+1 ≤ k := by omega
  have hv1 : (v:ℤ)+1 ≤ k := by omega
  have tpos : (0:ℤ)<t := by omega
  have ht4 : t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
  cases late
  · simp only [place, Bool.false_eq_true,if_false,pos] at hx
    simp only [tag, Bool.false_eq_true,if_false] at he
    have hpos : (0:ℤ) ≤ k+1-t := by omega
    have h3 : (j:ℤ) < v+t := by
      by_contra hb
      have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hb) hpos
      linarith only [hh,hx,mul_le_mul_of_nonneg_left hi1 tpos.le, mul_le_mul_of_nonneg_left hu2 tpos.le,
        mul_le_mul_of_nonneg_left h2 tpos.le,tpos]
    have h4 : (v:ℤ) < j+t := by
      by_contra hb
      have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hb) hpos
      linarith only [hh,hx,mul_le_mul_of_nonneg_left hu1 tpos.le, mul_le_mul_of_nonneg_left hi2 tpos.le,
        mul_le_mul_of_nonneg_left h2 tpos.le,tpos]
    have hjv : j=v := by rcases ht4 with rfl|rfl|rfl|rfl <;> omega
    subst v
    have hiu : (i:ℤ)=u := by
      apply mul_left_cancel₀ (ne_of_gt tpos)
      linarith only [hx]
    omega
  · simp only [place,if_true,pos,Nat.cast_add,Nat.cast_one] at hx
    simp only [tag,if_true] at he
    have hpos : (0:ℤ) ≤ k+1+t := by omega
    have h3 : (i:ℤ) < u+t := by
      by_contra hb
      have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hb) hpos
      linarith only [hh,hx,mul_le_mul_of_nonneg_left hj1 tpos.le,
        mul_nonneg tpos.le (Nat.cast_nonneg (α:=ℤ) v),sq_nonneg (t:ℤ),tpos]
    have h4 : (u:ℤ) < i+t := by
      by_contra hb
      have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hb) hpos
      linarith only [hh,hx,mul_le_mul_of_nonneg_left hv1 tpos.le,
        mul_nonneg tpos.le (Nat.cast_nonneg (α:=ℤ) j),sq_nonneg (t:ℤ),tpos]
    have hiu : i=u := by rcases ht4 with rfl|rfl|rfl|rfl <;> omega
    subst u
    have hjv : (j:ℤ)=v := by
      apply mul_left_cancel₀ (ne_of_gt tpos)
      linarith only [hx]
    omega

end Erdos176.Cycle
