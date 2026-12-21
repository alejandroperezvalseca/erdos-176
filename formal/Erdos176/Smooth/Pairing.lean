import Erdos176.Smooth.Transport
import Erdos176.Mirror.Project

/-! Realize the quadratic estimates as integer pairings on the same set of progressions. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

abbrev Vector := (ℤ × ℤ) → ℤ
def bracket (k : ℕ) (H J : Vector) : ℤ := ∑ P ∈ field k, H P*J P
def both (k : ℕ) (H : Vector) : Vector := fun P => H P+H (flipped k P)

lemma both_flip (k : ℕ) (H : Vector) (P : ℤ × ℤ) :
    both k H (flipped k P) = both k H P := by
  rw [both,flipped_twice,both,add_comm]

lemma swap (k : ℕ) (H J : Vector) : bracket k H J = bracket k J H := by
  unfold bracket
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma both_bracket (hk : 1 ≤ k) (H J : Vector) (hj : ∀ P, J (flipped k P)=J P) :
    bracket k (both k H) J = 2*bracket k H J := by
  have he := Mirror.flip_sum hk (fun P => H P*J P)
  simp only [hj] at he
  simp only [bracket,both,add_mul,sum_add_distrib,he,two_mul]

lemma bracket_both (hk : 1 ≤ k) (H J : Vector) (hj : ∀ P, J (flipped k P)=J P) :
    bracket k J (both k H) = 2*bracket k J H := by
  rw [swap,both_bracket hk H J hj,swap]

lemma both_cost (hk : 1 ≤ k) (H : Vector) :
    bracket k (both k H) (both k H) =
      2*((∑ P ∈ field k, H P^2)+∑ P ∈ field k, H P*H (flipped k P)) := by
  rw [both_bracket hk _ _ (both_flip _ _)]
  simp only [bracket,both,mul_add,sum_add_distrib,sq]

lemma both_upper (hk : 1 ≤ k) (H : Vector) :
    bracket k (both k H) (both k H) ≤ 4*(∑ P ∈ field k, H P^2) := by
  rw [both_cost hk]
  have he := Mirror.flip_sum hk (fun P => (H P)^2)
  have hc : (∑ P ∈ field k, 2*(H P*H (flipped k P))) ≤
      ∑ P ∈ field k, (H P^2+(H (flipped k P))^2) :=
    sum_le_sum fun P _ => by linarith only [sq_nonneg (H P-H (flipped k P))]
  rw [← mul_sum,sum_add_distrib,he] at hc
  linarith only [hc]

lemma z_flip (k : ℕ) (f : ℕ → ℤ) (P : ℤ × ℤ) :
    zsum k f (flipped k P)=zsum k f P := reverse_window k f P.1 P.2

def ends (k : ℕ) (f : ℕ → ℤ) := both k (test k 0 f)

lemma ends_square (safe : Safe (k^2) k f) (hk : 3 ≤ k) :
    bracket k (ends k f) (ends k f) ≤
    2*((k:ℤ)-1)*((k:ℤ)+2)*variance k 0 f := by
  rw [ends,both_cost (by omega : 1 ≤ k),test_diag safe (by omega) (by omega)]
  have he := Mirror.opposite safe (i:=0) (j:=0) (r:=0) le_rfl (by omega) (by simp [sq])
  simp only [Mirror.rim,max_eq_left (show 0≤1 by decide),height_int (by omega : 2*0<k),
    Nat.cast_zero,Nat.cast_one] at he ⊢
  linarith only [he]

lemma base_point {P : ℤ × ℤ} (hk : 1 ≤ k) (hP : P ∈ field k) (f : ℕ → ℤ) :
    test k 0 f P = if core k 0 P.1 then contrast k 0 f P.1 else 0 := by
  simp only [test,Center.selected,idx,Nat.cast_zero,zero_mul,add_zero,((mem_field hk).mp hP).2,and_true]

lemma contrast_tally (hs : Period.Signs f) (j : ℕ) (k : ℕ) :
    (∑ x ∈ (square k).filter (fun x => core k j x), |contrast k j f x|) = variance k j f := by
  rw [cells]
  simp only [contrast_abs hs]
  exact sum_congr rfl fun _ hb => mag_sum _ _ (mem_range.mp hb)

end Erdos176.Smooth
