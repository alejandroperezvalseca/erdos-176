import Erdos176.Smooth.ExteriorDiff
import Erdos176.Smooth.Period

/-! The single missing step on an outside test costs at most one copy of its maximum value. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def advance (H : Vector) : Vector := fun P => H (P.1+P.2,P.2)

lemma advance_cross (hs : Period.Signs f) (hk : 1 ≤ k) (H : Vector) {T : ℤ}
    (hH : ∀ P, |H P| ≤ T) :
    bracket k (test k 0 f) (advance H)-T*variance k 0 f ≤ bracket k (outer k f) H := by
  rw [at_base hk,outer_lift hk,← contrast_tally hs 0 k,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨d,_,he⟩ := narrow_omit hk (mem_filter.mp hx).2 (fun d => contrast k 0 f x*H (x+d,d))
  rw [he]
  simp only [advance]
  apply sub_le_sub le_rfl
  apply (le_abs_self _).trans
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hH _) (abs_nonneg _)

lemma beyond_potential (hs : Period.Signs f) (hk : 1 ≤ k) {u : ℕ → ℤ} {A : ℤ}
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A) :
    -(8*A*((k:ℤ)-1)*variance k 0 f) ≤ bracket k (beyond k f) (potential k L u f) := by
  let H := kernel L u (V k f)
  let J (b d : Circle k) := H (b+d) d
  have hh (b d : Circle k) : |H b d| ≤ 2*A*((k:ℤ)-1) :=
    kernel_bound L u _ b d (V_bound hs hk) hu ha
  have hx := advance_cross hs hk (potential k L u f) (fun P => hh P.1 P.2)
  have he : advance (potential k L u f)=lift J := by
    funext P
    simp only [advance,potential,lift,J,H,Int.cast_add]
  rw [he] at hx
  have ht := (abs_le.mp (periodic_cross hs hk (Nat.zero_le k) (H:=J)
    (fun b d => hh (b+d) d))).1
  rw [beyond,both_bracket hk _ _ (potential_flip _ _ _ _)]
  linarith only [hx,ht]

lemma step_lower (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hx : core k j x) (hj : j≤k) {s : ℤ} (hs : -(j:ℤ) ≤ s) (ht : s ≤ k) (hn : s ≠ 0) :
    -2*|contrast k j f x| ≤
      ∑ d ∈ used k x, contrast k j f x * atIdx f (x+s*d) := by
  rw [← mul_sum,sum_used hk (core_in hx),mul_zero,add_zero]
  have hh := abs_le.mp (row_balance safe hk hx hj hs ht hn)
  have he : |(∑ d ∈ steps k x, atIdx f (x+s*d))-atIdx f x| ≤ 2 := by
    rcases at_sign safe.sign x with h|h <;> rw [h] <;> exact abs_le.mpr (by omega)
  refine le_trans ?_ (neg_abs_le _)
  rw [abs_mul]
  linarith only [mul_le_mul_of_nonneg_left he (abs_nonneg (contrast k j f x))]

def bare (f : ℕ → ℤ) (s : ℤ) : Vector := fun P => atIdx f (P.1+s*P.2)

lemma bare_lower (safe : Safe (k^2) k f) (hk : 1 ≤ k) :
    -2*variance k 0 f ≤ bracket k (test k 0 f) (bare f 1) := by
  rw [at_base hk,← contrast_tally safe.sign 0 k,mul_sum]
  exact sum_le_sum fun _ hx => step_lower safe hk (s:=1) (mem_filter.mp hx).2 (Nat.zero_le _)
    (by omega) (by omega) (by decide)

lemma full_lower (safe : Safe (k^2) k f) (hk : 1 ≤ k) :
    -(3*((k:ℤ)-1)*variance k 0 f) ≤
      bracket k (test k 0 f) (advance (fun P => contrast k 0 f P.1)) := by
  let J (b d : Circle k) := V k f (b+d)
  have hh := (abs_le.mp (periodic_cross safe.sign hk (Nat.zero_le k) (H:=J)
    (fun b d => V_bound safe.sign hk (b+d)))).2
  have he : bracket k (test k 0 f) (advance (fun P => contrast k 0 f P.1)) =
      ((k:ℤ)-1)*bracket k (test k 0 f) (bare f 1)-bracket k (test k 0 f) (lift J) := by
    simp only [bracket,advance,bare,diff_eq hk,lift,J,one_mul,Int.cast_add,
      mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun P _ => by ring
  rw [he]
  linarith only [hh,mul_le_mul_of_nonneg_left (bare_lower safe hk) (show (0:ℤ) ≤ k-1 by omega)]

end Erdos176.Smooth
