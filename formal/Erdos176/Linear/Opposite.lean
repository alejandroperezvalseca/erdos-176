import Erdos176.Linear.Balance

/-! Only a small number of opposite residues can receive the same sign. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def fault (w : ZMod p → ℤ) (h : ℕ) (b : ZMod p) :=
  gap (w (b+h)) (-w b)

def badHalf [NeZero p] (w : ZMod p → ℤ) (h : ℕ) := ∑ b, fault w h b

lemma fault_pos (w : ZMod p → ℤ) (h : ℕ) (b : ZMod p) : 0≤fault w h b :=
  (gap_bounds _ _).1

lemma neg_sign {x : ℤ} (h : sign x) : sign (-x) := by
  rcases h with rfl|rfl <;> unfold sign <;> decide

variable {h : ℕ}
variable [NeZero k]
variable {R : Finset (ZMod k)} {σ : ZMod k → ℤ} {w : ZMod (k+1) → ℤ}

omit [NeZero k] in
lemma two_totals (safe : Safe (size k) k f) (hk : 4≤k)
    (hp : 2*h=k+1) (b : ZMod (k+1)) :
    |totals k (k+1) f b+totals k (k+1) f (b+h)| ≤ 10 := by
  have he := orbit_bound safe hk le_rfl (by decide : 2≤2) (by omega : 0<h) hp b
  simpa only [sum_range_succ,sum_range_zero,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,
    zero_add,add_zero] using he

lemma one_fault (R : Finset (ZMod k)) (safe : Safe (size k) k f) (hk : 4≤k)
    (hp : 2*h=k+1) (hs : binary σ) (hw : binary w) (b : ZMod (k+1)) :
    2*(R.card:ℤ)*fault w h b ≤
      10+2*|constantPart R σ|+2*misses k f (predict R σ w) b+
      2*misses k f (predict R σ w) (b+h) := by
  have he := abs_le.mp (two_totals safe hk hp b)
  have h0 := abs_le.mp (fit_error R safe.sign hs hw b)
  have h1 := abs_le.mp (fit_error R safe.sign hs hw (b+h))
  have hg := gap_abs (hw (b+h)) (neg_sign (hw b))
  rw [sub_neg_eq_add] at hg
  rw [fault,show 2*(R.card:ℤ)*gap (w (b+h)) (-w b) =
    |(R.card:ℤ)*(w (b+h)+w b)| by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),hg];ring]
  rw [abs_le]
  constructor <;> linarith only [he,h0,h1,le_abs_self (constantPart R σ),neg_le_abs (constantPart R σ)]

lemma fault_cost (R : Finset (ZMod k)) (safe : Safe (size k) k f) (hk : 4≤k)
    (hp : 2*h=k+1) (hs : binary σ) (hw : binary w) :
    (R.card:ℤ)*badHalf w h ≤
      10*((k:ℤ)+1)+4*errors k f (predict R σ w)+R.card*|∑ x, w x| := by
  have he := sum_le_sum (s:=univ) (fun b _ => one_fault R safe hk hp hs hw b)
  simp only [← mul_sum,sum_add_distrib,shift_right,miss_sum,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,Nat.cast_succ] at he
  unfold badHalf
  linarith only [he,intercept R safe hk hs hw]

end Erdos176.Linear
