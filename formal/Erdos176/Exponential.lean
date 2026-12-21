import Erdos176.Bound
import Erdos176.Goss.Reduction
import Erdos176.Mersenne
import Mathlib.Data.Real.Sqrt

/-!
The two exponential questions in Formal Conjectures, Erdős problem 176.
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/176.lean

We work with the same positive step, initial interval, and real discrepancy.
The proof uses the weighted second moment and the length-three obstruction.
It does not import the large matrix calculations for Goss's sharper bound.
-/
namespace Erdos176
open Finset

/-- A discrepancy threshold on a prescribed initial interval. -/
def ForcesDiscrepancy (k : ℕ) (ℓ : ℝ) (N : ℕ) : Prop :=
  ∀ s : ℕ → ℤ, (∀ j, 1 ≤ j → j ≤ N → s j = 1 ∨ s j = -1) →
    ∃ a d : ℕ, 0 < d ∧ 1 ≤ a ∧ a + (k-1)*d ≤ N ∧
      ℓ ≤ |((∑ i ∈ range k, s (a+i*d) : ℤ) : ℝ)|

namespace Exponential

/-- The cubic bound for the square-root threshold fits inside 3^k. -/
lemma cubic (k : ℕ) (hk : 3 ≤ k) :
    2*(k-1) + 2*k*(k-1)^2 - 1 ≤ 3^k := by
  suffices 2*(k-1) + 2*k*(k-1)^2 ≤ 3^k + 1 by omega
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_succ (3 : ℕ) (3+j)]
    simp only [show 3 + j - 1 = 2+j by omega, Nat.add_sub_cancel] at ih ⊢
    linarith only [ih, Nat.zero_le j, Nat.zero_le (j^2), Nat.zero_le (j^3)]

/-- One integer inequality suffices for both questions as soon as k ≥ 2. -/
lemma large_sum (k : ℕ) (hk : 2 ≤ k) (s : ℕ → ℤ)
    (hs : ∀ i, 1 ≤ i → i ≤ 3^k → s i = 1 ∨ s i = -1) :
    ∃ a d : ℕ, 0 < d ∧ 1 ≤ a ∧ a+(k-1)*d ≤ 3^k ∧ (k:ℤ) ≤ ap k s a d ^ 2 := by
  have sqs (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ 3^k) : s i ^ 2 = 1 := by
    rcases hs i hi hu with e|e <;> rw [e] <;> decide
  by_cases h : k = 2
  · subst k
    obtain ⟨a,d,ha,hd,he,hv⟩ := Goss.even_case 2 (by decide) (by decide) s
      (fun i hi hu => sqs i hi (hu.trans (by decide)))
    refine ⟨a,d,hd,ha,he.trans (by decide),?_⟩
    rw [abs_eq_max_neg, max_def] at hv
    split at hv <;> norm_num <;> nlinarith
  have h3 : 3 ≤ k := by omega
  let f (i : ℕ) := if s i ^ 2 = 1 then s i else 1
  have hf (i : ℕ) : f i ^ 2 = 1 := by unfold f; split <;> simp_all
  obtain ⟨a,d,ha,hd,he,hv⟩ := root k h3 f hf
  have hu := he.trans (cubic k h3)
  refine ⟨a,d,hd,ha,hu,?_⟩
  have heq : ap k f a d = ap k s a d := by
    apply sum_congr rfl
    intro i hi
    have hl := Nat.mul_le_mul_right d (show i ≤ k-1 from Nat.le_sub_one_of_lt (mem_range.mp hi))
    exact if_pos (sqs _ (by omega) (by omega))
  rwa [heq] at hv

theorem two_at_three (k : ℕ) (hk : 2 ≤ k) : ForcesDiscrepancy k 2 (3^k) := by
  intro s hs
  obtain ⟨a,d,hd,ha,he,hv⟩ := large_sum k hk s hs
  refine ⟨a,d,hd,ha,he,?_⟩
  have h : 2 ≤ |ap k s a d| := by
    by_contra! hb
    obtain ⟨hl,hu⟩ := abs_lt.mp hb
    have h1 : -1 ≤ ap k s a d ∧ ap k s a d ≤ 1 := by omega
    nlinarith only [hv, show (2:ℤ) ≤ k by exact_mod_cast hk,
      mul_nonneg (sub_nonneg.mpr h1.2) (sub_nonneg.mpr h1.1)]
  change 2 ≤ |(ap k s a d : ℝ)|
  exact_mod_cast h

theorem root_at_three (k : ℕ) (hk : 1 ≤ k) :
    ForcesDiscrepancy k (Real.sqrt k) (3^k) := by
  intro s hs
  by_cases h : k = 1
  · subst k
    refine ⟨1,1,by decide,by decide,by decide,?_⟩
    rcases hs 1 (by decide) (by decide) with e|e <;> simp [e]
  obtain ⟨a,d,hd,ha,he,hv⟩ := large_sum k (by omega) s hs
  refine ⟨a,d,hd,ha,he,?_⟩
  change Real.sqrt k ≤ |(ap k s a d : ℝ)|
  rw [Real.sqrt_le_left (abs_nonneg _), sq_abs]
  exact_mod_cast hv

/-- At length three both thresholds force an integral absolute sum of at least two.
The stripe construction on eight positions rules out base two. -/
lemma lower {C : ℕ} {ℓ : ℝ} (hℓ : 1 < ℓ) (h : ForcesDiscrepancy 3 ℓ (C^3)) :
    3 ≤ C := by
  by_contra! hc
  have hu := Nat.pow_le_pow_left (show C ≤ 2 by omega) 3
  apply mersenne_lower 1 3 (C^3) (by decide) (by decide) (hu.trans_lt (by decide))
  intro s hs
  obtain ⟨a,d,hd,ha,he,hv⟩ := h s (fun i hi hu => Cert.sign_of_sq (hs i hi hu))
  refine ⟨a,d,ha,hd,he,?_⟩
  have hh : (1:ℝ) < |(ap 3 s a d : ℝ)| := hℓ.trans_le hv
  have hi : (1:ℤ) < |ap 3 s a d| := by exact_mod_cast hh
  omega

theorem least_two : IsLeast {C : ℕ | ∀ k : ℕ, 2 ≤ k → ForcesDiscrepancy k 2 (C^k)} 3 :=
  ⟨two_at_three, fun _ h => lower (by norm_num : (1:ℝ) < 2) (h 3 (by decide))⟩

theorem least_root :
    IsLeast {C : ℕ | ∀ k : ℕ, 1 ≤ k → ForcesDiscrepancy k (Real.sqrt k) (C^k)} 3 := by
  refine ⟨root_at_three, fun _ h => lower ?_ (h 3 (by decide))⟩
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

end Exponential

theorem erdos_176_l_equals_2 :
    ∃ C : ℕ, 1 < C ∧ ∀ k : ℕ, 2 ≤ k → ForcesDiscrepancy k 2 (C^k) :=
  ⟨3, by decide, Exponential.two_at_three⟩

theorem erdos_176_l_equals_sqrtk :
    ∃ C : ℕ, 1 < C ∧ ∀ k : ℕ, 1 ≤ k → ForcesDiscrepancy k (Real.sqrt k) (C^k) :=
  ⟨3, by decide, Exponential.root_at_three⟩

end Erdos176
