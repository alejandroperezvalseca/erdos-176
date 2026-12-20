import Erdos176.Cycle.Hits

/-! Count the two-sign test twice and the three-sign test once. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable [NeZero p] {h : ℕ} {w G : ZMod p → ℤ}

/-- The two complements of C and 2C inside A can both be paid for by their sizes. -/
lemma mixed_delta (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G) :
    2*(∑ d ∈ firstSet w, delta G d) + (∑ d ∈ goodSet w, delta G d) ≤ (p:ℤ)^2 := by
  let R (d : ZMod p) := (p:ℤ) - delta G d
  have rpos (d) : 0 ≤ R d := sub_nonneg.mpr (delta_bounds _ _).2
  have h1 := sum_le_sum (s:=goodSet w) (fun d _ =>
    (show delta G d ≤ R d + R (step2 d) by
      unfold R
      linarith only [delta_double hg d]))
  rw [sum_add_distrib] at h1
  have h2 := sum_le_sum_of_subset_of_nonneg (f:=R) (double_sub w) (fun i _ _ => rpos i)
  rw [sum_image (step_inj hp hw ha)] at h2
  have h3 := sum_le_sum_of_subset_of_nonneg (f:=R) (good_sub w) (fun i _ _ => rpos i)
  have he : (∑ d ∈ firstSet w, R d) =
      (firstSet w).card*(p:ℤ) - ∑ d ∈ firstSet w, delta G d := by
    simp only [R,sum_sub_distrib,sum_const,nsmul_eq_mul]
  have h4 := congrArg (fun z : ℤ => z*p) (first_size hp hw ha)
  linarith only [h1,h2,h3,he,h4]

def shortHit (w G : ZMod p → ℤ) (i j : ZMod p) :=
  if allowed w (i-j) then direction (G i) (G j) (w (i-j)) else 0

def mixed (w G : ZMod p → ℤ) (i j : ZMod p) :=
  2*shortHit w G i j + hit w G i j

omit [NeZero p] in
lemma short_nonneg (w G : ZMod p → ℤ) (i j : ZMod p) : 0 ≤ shortHit w G i j := by
  unfold shortHit direction
  split
  · split
    · exact (gap_bounds _ _).1
    · exact le_rfl
  · exact le_rfl

omit [NeZero p] in
lemma mixed_nonneg (w G : ZMod p → ℤ) (i j : ZMod p) : 0 ≤ mixed w G i j := by
  unfold mixed
  have := short_nonneg w G i j
  have := hit_nonneg w G i j
  omega

lemma short_row (w G : ZMod p → ℤ) (i : ZMod p) :
    (∑ j, shortHit w G i j) = ∑ d ∈ firstSet w, direction (G i) (G (i-d)) (w d) := by
  unfold firstSet
  rw [sum_filter]
  apply Fintype.sum_equiv (Equiv.subLeft i)
  intro j
  simp [shortHit]

lemma mixed_total (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G) :
    2*(∑ i, ∑ j, mixed w G i j) ≤ (p:ℤ)^2 := by
  have eq (S : Finset (ZMod p)) :
      2*(∑ i, ∑ d ∈ S, direction (G i) (G (i-d)) (w d)) = ∑ d ∈ S, delta G d := by
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun d _ => one_way hg d (hw d)
  simp only [mixed,sum_add_distrib,← mul_sum,short_row,hit_row]
  linarith only [eq (firstSet w),eq (goodSet w),mixed_delta hp hw ha hg]

lemma mixed_limit (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G)
    (k : ℕ) (hk : k≤p) :
    2*(∑ i ∈ range k, ∑ j ∈ range k, mixed w G i j) ≤ (p:ℤ)^2 := by
  have hi : Set.InjOn (fun i : ℕ => (i:ZMod p)) (range k : Set ℕ) := by
    intro i h1 j h2 he
    exact cast_inj_lt i j (lt_of_lt_of_le (mem_range.mp h1) hk)
      (lt_of_lt_of_le (mem_range.mp h2) hk) he
  have h1 := sum_le_sum (s:=range k) (fun i _ =>
    partial_sum (range k) univ (fun j : ℕ => (j:ZMod p)) (mixed w G i) hi
      (fun _ _ => mem_univ _) (mixed_nonneg _ _ _))
  have h2 := partial_sum (range k) univ (fun i : ℕ => (i:ZMod p)) (fun i => ∑ j, mixed w G i j)
    hi (fun _ _ => mem_univ _) (fun _ => sum_nonneg (fun _ _ => mixed_nonneg _ _ _ _))
  linarith only [h1,h2,mixed_total hp hw ha hg]


end Erdos176.Cycle
