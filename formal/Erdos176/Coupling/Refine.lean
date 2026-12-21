import Erdos176.Coupling.Bound
import Erdos176.Coupling.Shrink

/-! Eliminate the initial variance using the first trimmed column alone. -/
namespace Erdos176.Coupling
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {a U Z den : ℤ} {c n w : ℕ → ℤ}

def expense (k M : ℕ) (a U Z : ℤ) (n : ℕ → ℤ) :=
  a*(U+∑ j ∈ range M, n j)+2*Z*((k:ℤ)+1)*((k:ℤ)-3+a)^2

def demand (a Z : ℤ) (c : ℕ → ℤ) (j : ℕ) :=
  a*c j - (if j=1 then Z*(a-2) else 0)

def Enough (k M : ℕ) (a U Z den : ℤ) (c n w : ℕ → ℤ) : Prop :=
  2 ≤ a ∧ 0 ≤ Z ∧ 0 ≤ den ∧
  (∀ j ∈ range M, 0 ≤ demand a Z c j) ∧
  den*expense k M a U Z n < ∑ j ∈ range M, demand a Z c j*w j

instance (k M : ℕ) (a U Z den : ℤ) (c n w : ℕ → ℤ) : Decidable (Enough k M a U Z den c n w) := by
  unfold Enough
  infer_instance

lemma total_demand (hm : 1<M) (a Z : ℤ) (c W : ℕ → ℤ) :
    (∑ j ∈ range M, demand a Z c j*W j) =
      a*(∑ j ∈ range M, c j*W j)-Z*(a-2)*W 1 := by
  have he (j : ℕ) : demand a Z c j*W j =
      a*(c j*W j)-(if j=1 then Z*(a-2)*W 1 else 0) := by
    unfold demand
    split_ifs with h
    · subst j;ring
    · ring
  simp only [he,sum_sub_distrib,← mul_sum,sum_ite_eq',if_pos (mem_range.mpr hm)]

lemma exclude (hs : Period.Signs f) (hk : 3≤k) (hm : 1<M)
    (ok : Enough k M a U Z den c n w)
    (hw : ∀ j<M, w j ≤ den*variance k j f)
    (hp : (∑ j ∈ range M, (c j*variance k j f-n j)) ≤ U+Z*variance k 0 f) : False := by
  obtain ⟨ha,hz,hd,hc,he⟩ := ok
  have hh (j : ℕ) (hj : j ∈ range M) :
      demand a Z c j*w j ≤ den*(demand a Z c j*variance k j f) := by
    rw [mul_left_comm den]
    exact mul_le_mul_of_nonneg_left (hw j (mem_range.mp hj)) (hc j hj)
  have ht := sum_le_sum hh
  rw [← mul_sum,total_demand hm a Z c (fun j => variance k j f)] at ht
  rw [sum_sub_distrib] at hp
  have hb : a*(∑ j ∈ range M, c j*variance k j f)-Z*(a-2)*variance k 1 f ≤
      expense k M a U Z n := by
    unfold expense
    linarith only [mul_le_mul_of_nonneg_left hp (show 0≤a by omega),
      mul_le_mul_of_nonneg_left (trim_one hs hk ha) hz]
  exact (not_lt.mpr (ht.trans (mul_le_mul_of_nonneg_left hb hd))) he

end Erdos176.Coupling
