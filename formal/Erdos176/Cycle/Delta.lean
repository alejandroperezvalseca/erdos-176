import Erdos176.Cycle.Halves

/-! Count changes between positions separated by d and by twice d. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

variable [NeZero p] {h : ℕ} {w G : ZMod p → ℤ}

def delta (G : ZMod p → ℤ) (d : ZMod p) :=
  ∑ i, gap (G i) (G (i-d))

lemma delta_bounds (G : ZMod p → ℤ) (d : ZMod p) :
    0 ≤ delta G d ∧ delta G d ≤ p := by
  constructor
  · exact sum_nonneg (fun _ _ => (gap_bounds _ _).1)
  · have hh := sum_le_sum (s:=univ) (fun i _ => (gap_bounds (G i) (G (i-d))).2)
    simpa [delta,ZMod.card] using hh

lemma sub_shift (H : ZMod p → ℤ) (d : ZMod p) :
    (∑ i, H (i-d)) = ∑ i, H i :=
  Fintype.sum_equiv (Equiv.subRight d) _ _ (by intro; rfl)

lemma delta_double (hg : binary G) (d : ZMod p) :
    2*delta G d + delta G (step2 d) ≤ 2*(p:ℤ) := by
  have hh (i : ZMod p) (_ : i ∈ univ) :
      gap (G i) (G (i-d)) + gap (G (i-d)) (G (i-d-d)) +
        gap (G i) (G (i-step2 d)) ≤ 2 := by
    rw [step2,← sub_sub]
    exact gap_triangle (hg _) (hg _) (hg _)
  have he := sub_shift (fun i => gap (G i) (G (i-d))) d
  have h := sum_le_sum hh
  simp only [sum_add_distrib,he,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at h
  unfold delta
  linarith

lemma delta_total (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G) :
    3*(∑ d ∈ goodSet w, delta G d) ≤ (p:ℤ)^2 := by
  let R (d : ZMod p) := (p:ℤ)-delta G d
  have rpos (d) : 0 ≤ R d := sub_nonneg.mpr (delta_bounds _ _).2
  have h1 := sum_le_sum (s:=goodSet w) (fun d _ =>
    (show 2*delta G d ≤ (p:ℤ)+R (step2 d) by
      unfold R
      linarith only [delta_double hg d]))
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h1
  have h2 := sum_le_sum_of_subset_of_nonneg (f:=R) (double_sub w) (fun i _ _ => rpos i)
  rw [sum_image (step_inj hp hw ha)] at h2
  have h3 := sum_le_sum_of_subset_of_nonneg (f:=delta G) (good_sub w)
    (fun i _ _ => (delta_bounds _ _).1)
  have h4 : ((goodSet w).card:ℤ) ≤ (firstSet w).card := by
    exact_mod_cast card_le_card (good_sub w)
  have h5 : (∑ d ∈ firstSet w, R d) =
      (firstSet w).card*(p:ℤ) - ∑ d ∈ firstSet w, delta G d := by
    simp only [R,sum_sub_distrib,sum_const,nsmul_eq_mul]
  have h6 := congrArg (fun z : ℤ => z*p) (first_size hp hw ha)
  linarith only [h1,h2,h3,h5,h6,mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α:=ℤ) p)]

end Erdos176.Cycle
