import Erdos176.Smooth.Correlation

/-!
Symmetric averaging of the two ends of a cycle. The deficit is
a first difference of a finite antisymmetric sum.
-/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000
def slots (v : Circle k → ℤ) (i : ℕ) (b d : Circle k) :=
  v (b+i*d) + v (b-(i+1)*d)

def delta (v : Circle k → ℤ) (i : ℕ) (b d : Circle k) :=
  v (b-(i+1)*d) - v (b+(i+1)*d)

def tail (L : ℕ) (u : ℕ → ℤ) (i : ℕ) :=
  ∑ j ∈ range L, if i<j then u j else 0

def kernel (L : ℕ) (u : ℕ → ℤ) (v : Circle k → ℤ) (b d : Circle k) :=
  ∑ i ∈ range L, u i * slots v i b d

def flux (L : ℕ) (u : ℕ → ℤ) (v : Circle k → ℤ) (b d : Circle k) :=
  ∑ i ∈ range L, tail L u i * delta v i b d

variable (L : ℕ) (u : ℕ → ℤ) (v : Circle k → ℤ) (b d : Circle k)

lemma tail_nonneg (hu : ∀ i, 0 ≤ u i) (i : ℕ) : 0 ≤ tail L u i := by
  unfold tail
  apply sum_nonneg
  intro j _
  split_ifs
  · exact hu j
  · exact le_rfl

lemma kernel_flip : kernel L u v (b-d) (-d) = kernel L u v b d := by
  unfold kernel
  refine sum_congr rfl fun i _ => ?_
  rw [slots,slots,show b-d+i*(-d)=b-(i+1)*d by ring,
    show b-d-(i+1)*(-d)=b+i*d by ring,add_comm]

lemma flux_neg : flux L u v b (-d) = -flux L u v b d := by
  simp only [flux,delta,mul_neg,sub_neg_eq_add,← sub_eq_add_neg,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma flux_zero : flux L u v b 0 = 0 := by simp [flux,delta]

lemma skew (i : ℕ) : (∑ x : Circle k, v x*delta v i x d) = 0 := by
  simp only [delta,mul_sub,sum_sub_distrib]
  apply sub_eq_zero.mpr
  refine Fintype.sum_equiv (Equiv.subRight ((i+1)*d)) _ _ ?_
  intro x
  change _ = v (x-(i+1)*d)*v (x-(i+1)*d+(i+1)*d)
  rw [sub_add_cancel,mul_comm]

lemma flux_orthogonal : (∑ x : Circle k, v x*flux L u v x d) = 0 := by
  simp only [flux,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  have he (x : Circle k) : v x * (tail L u i * delta v i x d) =
      tail L u i * (v x*delta v i x d) := by ring
  simp only [he,← mul_sum,skew, mul_zero]

lemma flux_small (F : ℕ → ℤ) :
    (∑ i ∈ range L, tail L u i * F i) =
    ∑ j ∈ range L, u j * ∑ i ∈ range j, F i := by
  simp only [tail,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  rw [← sum_filter,mul_sum]
  have hs : (range L).filter (fun i => i<j)=range j := by
    ext i
    simp only [mem_filter,mem_range]
    have := mem_range.mp hj
    omega
  rw [hs]

lemma step (i : ℕ) :
    delta v i b d - delta v i (b-d) d = slots v i b d - slots v (i+1) b d := by
  unfold slots delta
  push_cast
  rw [show b-d-(i+1)*d = b-(i+1+1)*d by ring,
    show b-d+(i+1)*d=b+i*d by ring]
  ring

lemma derivative {A : ℤ} (ha : ∑ i ∈ range L, u i = A) :
    flux L u v b d - flux L u v (b-d) d =
    A*(v b+v (b-d)) - kernel L u v b d := by
  have he (j : ℕ) : (∑ i ∈ range j, (delta v i b d-delta v i (b-d) d)) =
      v b+v (b-d)-slots v j b d := by
    induction j with
    | zero => simp [slots]
    | succ j ih =>
      rw [sum_range_succ,ih,step]
      ring
  unfold flux kernel
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  rw [flux_small L u (fun i => delta v i b d-delta v i (b-d) d)]
  simp only [he,mul_sub,sum_sub_distrib,← sum_mul,ha]

lemma kernel_bound {a A : ℤ} (hv : ∀ x, |v x| ≤ a)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i = A) :
    |kernel L u v b d| ≤ 2*A*a := by
  have hx (i : ℕ) (_ : i ∈ range L) : |u i*slots v i b d| ≤ u i*(a+a) := by
    rw [abs_mul,abs_of_nonneg (hu i),slots]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hv _) (hv _))) (hu i)
  have he := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hx)
  rw [← sum_mul,ha] at he
  unfold kernel
  linarith only [he]

lemma kernel_zero {A : ℤ} (ha : ∑ i ∈ range L, u i = A) :
    kernel L u v b 0 = 2*A*v b := by
  simp only [kernel,slots,mul_zero,add_zero,sub_zero,← sum_mul,ha]
  ring

end Erdos176.Smooth
