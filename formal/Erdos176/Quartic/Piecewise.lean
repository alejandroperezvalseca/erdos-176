import Erdos176.Quartic.Active

/-! Exact integration of cubics at three interior rational nodes.
On each piece the cutoff can only add the boundary value to the drop. -/
namespace Erdos176.Quartic
open Finset

set_option maxHeartbeats 900000

def clear (s : Finset ℚ) (u v : ℚ) := ∀ t ∈ s, u < t → v ≤ t

lemma pieces (F : ℚ → ℚ) (s : Finset ℚ) (a b : ℚ) (hab : a < b)
    (step : ∀ u v, a ≤ u → u < v → v ≤ b → clear s u v → F v ≤ F u) :
    F b ≤ F a := by
  induction s using Finset.induction_on generalizing a b with
  | empty => exact step a b le_rfl hab le_rfl (by simp [clear])
  | @insert c s _ ih =>
    by_cases h : a < c ∧ c < b
    · have h1 := ih a c h.1 (by
        intro u v hu hv hw hs
        apply step u v hu hv (hw.trans h.2.le)
        intro t ht ht'
        rcases mem_insert.mp ht with rfl|e
        · exact hw
        · exact hs t e ht')
      have h2 := ih c b h.2 (by
        intro u v hu hv hw hs
        apply step u v (h.1.le.trans hu) hv hw
        intro t ht ht'
        rcases mem_insert.mp ht with rfl|e
        · exact False.elim ((not_lt.mpr hu) ht')
        · exact hs t e ht')
      exact h2.trans h1
    apply ih a b hab
    intro u v hu hv hw hs
    apply step u v hu hv hw
    intro t ht ht'
    rcases mem_insert.mp ht with rfl|e
    · exact hw.trans (le_of_not_gt fun h' => h ⟨hu.trans_lt ht',h'⟩)
    · exact hs t e ht'

def quad (u v : ℚ) (f : ℚ → ℚ) :=
  (v-u)/8*(3*f ((5*u+v)/6) + 2*f ((u+v)/2) + 3*f ((u+5*v)/6))

lemma quad_mono {u v : ℚ} (huv : u < v) {f g : ℚ → ℚ}
    (h : ∀ t, u < t → t < v → f t ≤ g t) : quad u v f ≤ quad u v g := by
  unfold quad
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  linarith only [h ((5*u+v)/6) (by linarith) (by linarith),
    h ((u+v)/2) (by linarith) (by linarith), h ((u+5*v)/6) (by linarith) (by linarith)]

lemma quad_congr {u v : ℚ} (huv : u < v) {f g : ℚ → ℚ}
    (h : ∀ t, u < t → t < v → f t = g t) : quad u v f = quad u v g :=
  le_antisymm (quad_mono huv fun t ht h' => (h t ht h').le)
    (quad_mono huv fun t ht h' => (h t ht h').ge)

lemma quad_sum {ι : Type} (s : Finset ι) (u v : ℚ) (f : ι → ℚ → ℚ) :
    (∑ i ∈ s, quad u v (f i)) = quad u v (fun t => ∑ i ∈ s, f i t) := by
  simp only [quad, sum_add_distrib, ← mul_sum]

lemma stays {a s u v : ℚ} (hs : 0 ≤ s) (hu : 0 < a-s*u)
    (hc : u < a/s → v ≤ a/s) : 0 ≤ a-s*v := by
  rcases hs.eq_or_lt with h|h
  · rw [← h] at hu ⊢
    linarith
  have hh : u < a/s := (lt_div_iff₀ h).mpr (by linarith)
  have he := (le_div_iff₀ h).mp (hc hh)
  linarith

lemma interior_pos {a s u v t : ℚ} (hs : 0 ≤ s) (hu : 0 < a-s*u)
    (hv : 0 ≤ a-s*v) (ht : t < v) : 0 < a-s*t := by
  rcases hs.eq_or_lt with h|h
  · rw [← h] at hu ⊢
    linarith
  linarith only [hv, mul_lt_mul_of_pos_left ht h]

lemma clip_drop (F G : ℚ → ℚ → ℚ) (a b s z u v : ℚ)
    (hs : 0 ≤ s) (hz : 0 ≤ z) (huv : u < v)
    (hc : u < a/s → v ≤ a/s) (hc' : u < b/z → v ≤ b/z)
    (hid : F (a-s*u) (b-z*u) - F (a-s*v) (b-z*v) =
      quad u v (fun t => G (a-s*t) (b-z*t))) :
    let drop := clipped F (a-s*u) (b-z*u) - clipped F (a-s*v) (b-z*v)
    let change := quad u v (fun t => clipped G (a-s*t) (b-z*t))
    drop = change ∨ (∃ x y, x = a-s*v ∧ y = b-z*v ∧
      0 ≤ x ∧ 0 ≤ y ∧ (x=0 ∨ y=0) ∧ drop = change + F x y) := by
  dsimp only
  by_cases h : 0 < a-s*u ∧ 0 < b-z*u
  · have h1 := stays hs h.1 hc
    have h2 := stays hz h.2 hc'
    have hq : quad u v (fun t => clipped G (a-s*t) (b-z*t)) =
        quad u v (fun t => G (a-s*t) (b-z*t)) := by
      apply quad_congr huv
      intro t _ ht
      exact if_pos ⟨interior_pos hs h.1 h1 ht, interior_pos hz h.2 h2 ht⟩
    rw [hq, ← hid]
    simp only [clipped, if_pos h]
    by_cases he : 0 < a-s*v ∧ 0 < b-z*v
    · exact Or.inl (by rw [if_pos he])
    refine Or.inr ⟨a-s*v,b-z*v,rfl,rfl,h1,h2,?_,?_⟩
    · by_cases eq : a-s*v=0
      · exact Or.inl eq
      · exact Or.inr (le_antisymm (le_of_not_gt fun hh => he ⟨lt_of_le_of_ne h1 (Ne.symm eq),hh⟩) h2)
    · rw [if_neg he]
      ring
  left
  have hh (t : ℚ) (ht : u ≤ t) : ¬ (0 < a-s*t ∧ 0 < b-z*t) := by
    intro e
    apply h
    constructor
    · linarith only [e.1, mul_le_mul_of_nonneg_left ht hs]
    · linarith only [e.2, mul_le_mul_of_nonneg_left ht hz]
  have hq : quad u v (fun t => clipped G (a-s*t) (b-z*t)) = quad u v (fun _ => 0) := by
    apply quad_congr huv
    intro t ht _
    exact if_neg (hh t ht.le)
  rw [hq]
  simp only [clipped, if_neg h, if_neg (hh v huv.le)]
  simp [quad]

end Erdos176.Quartic
