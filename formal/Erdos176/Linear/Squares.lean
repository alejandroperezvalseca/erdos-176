import Erdos176.Linear.Periods

/-! A second moment on the cycle, computed as a sum of pair correlations. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable [NeZero p] {J : ℕ}

def moment (w : ZMod p → ℤ) (J : ℕ) (d : ZMod p) :=
  ∑ x, (∑ i ∈ range J, w (x+i*d))^2

def productAt (w : ZMod p → ℤ) (d : ZMod p) (i j : ℕ) :=
  ∑ x, w (x+i*d)*w (x+j*d)

lemma moment_pos (w : ZMod p → ℤ) (J : ℕ) (d : ZMod p) : 0 ≤ moment w J d := by
  unfold moment
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma expand (w : ZMod p → ℤ) (J : ℕ) (d : ZMod p) :
    moment w J d = ∑ i ∈ range J, ∑ j ∈ range J, productAt w d i j := by
  unfold moment productAt
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma product_shift (w : ZMod p → ℤ) (i j : ℕ) :
    (∑ d, productAt w d i j) = correlate w ((j:ZMod p)-i) := by
  rw [correlate,sum_comm]
  refine sum_congr rfl fun d _ => ?_
  unfold productAt
  refine Fintype.sum_equiv (Equiv.addRight (i*d)) _ _ ?_
  intro x
  change w (x+i*d)*w (x+j*d) = w (x+i*d)*w (x+i*d+((j:ZMod p)-i)*d)
  rw [show x+i*d+((j:ZMod p)-i)*d=x+j*d by ring]

lemma product_diag {w : ZMod p → ℤ} (hw : binary w) (i : ℕ) :
    (∑ d, productAt w d i i) = (p:ℤ)^2 := by
  have he (x : ZMod p) : w x*w x=1 := by rcases hw x with h|h <;> rw [h] <;> decide
  simp only [productAt,he,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,sq]

lemma plus_diff (w : ZMod p → ℤ) (a : ZMod p) :
    (∑ x, gap (w (x+a)) (w x)) = distance w a := by
  simpa only [add_sub_cancel_right,distance] using
    shift_right (fun x => gap (w x) (w (x-a))) a

lemma product_floor {w : ZMod p → ℤ} (hw : binary w) (d : ZMod p)
    (hi : i<J) (hj : j<J) :
    (p:ℤ)-4*J*distance w d ≤ productAt w d i j := by
  have hh (x : ZMod p) (_ : x ∈ (univ:Finset (ZMod p))) :
      1-2*gap (w (x+i*d)) (w x)-2*gap (w (x+j*d)) (w x) ≤
        w (x+i*d)*w (x+j*d) := by
    have hu := walk (w (x+i*d)) (w x) (w (x+j*d))
    rw [gap_symm (w x)] at hu
    linarith only [hu,gap_id (hw (x+i*d)) (hw (x+j*d))]
  have he := sum_le_sum hh
  simp only [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,
    ← mul_sum,plus_diff] at he
  have ht := mul_le_mul_of_nonneg_right (show (i:ℤ)+j ≤ 2*J by omega) (distance_pos w d)
  unfold productAt
  linarith only [he,ht,distance_mul w d i,distance_mul w d j]

lemma moment_floor {w : ZMod p → ℤ} (hw : binary w) (d : ZMod p) (J : ℕ) :
    (J:ℤ)^2*p ≤ moment w J d + 4*(J:ℤ)^3*distance w d := by
  have he := sum_le_sum (s:=range J) fun i hi => sum_le_sum (s:=range J) fun j hj =>
    product_floor hw d (mem_range.mp hi) (mem_range.mp hj)
  simp only [sum_const,card_range,nsmul_eq_mul] at he
  rw [expand]
  linarith only [he]

end Erdos176.Linear
