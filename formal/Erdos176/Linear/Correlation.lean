import Erdos176.Linear.Opposite

/-! Bound the correlations averaged over all directions, including nonunits. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def correlate [NeZero p] (w : ZMod p → ℤ) (s : ZMod p) :=
  ∑ x, ∑ d, w x * w (x+s*d)

lemma double_sum [NeZero p] (F : ZMod p → ℤ) (s : ZMod p) :
    (∑ x, ∑ d, F (x+s*d)) = (p:ℤ)*∑ b, F b := by
  rw [sum_comm]
  simp only [shift_right,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

variable [NeZero k]
variable {R : Finset (ZMod k)} {σ : ZMod k → ℤ} {w : ZMod (k+1) → ℤ}

lemma one_correlation (R : Finset (ZMod k)) (safe : Safe (size k) k f) (hk : 4≤k)
    (hs : binary σ) (hw : binary w) {s : ZMod (k+1)} (hn : s≠0) (x : ZMod (k+1)) :
    (R.card:ℤ)*(∑ d, w x*w (x+s*d)) ≤
      5*((k:ℤ)+1)+((k:ℤ)+1)*|constantPart R σ|+
      2*(∑ d, misses k f (predict R σ w) (x+s*d)) := by
  have he := sum_le_sum (s:=univ) (fun d _ => fit_error R safe.sign hs hw (x+s*d))
  have ht := (abs_sum_le_sum_abs _ _).trans he
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul,Nat.cast_succ,abs_le] at ht
  have hu := abs_le.mp (full_bound safe hk le_rfl hn x)
  rw [Nat.cast_succ] at hu
  unfold full at hu
  have hh := abs_le.mp (le_refl |constantPart R σ|)
  have hl := mul_le_mul_of_nonneg_left hh.1 (show (0:ℤ)≤k+1 by positivity)
  have hr := mul_le_mul_of_nonneg_left hh.2 (show (0:ℤ)≤k+1 by positivity)
  rw [← mul_sum]
  rcases hw x with hx|hx <;> rw [hx] <;> linarith only [ht,hu,hl,hr]

lemma corr_cost (R : Finset (ZMod k)) (safe : Safe (size k) k f) (hk : 4≤k)
    (hs : binary σ) (hw : binary w) {s : ZMod (k+1)} (hn : s≠0) :
    (R.card:ℤ)*correlate w s ≤ ((k:ℤ)+1)*
      (10*((k:ℤ)+1)+4*errors k f (predict R σ w)+R.card*|∑ x, w x|) := by
  have he := sum_le_sum (s:=univ) fun x _ => one_correlation R safe hk hs hw hn x
  rw [← mul_sum,sum_add_distrib,← mul_sum,double_sum,miss_sum,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_succ] at he
  unfold correlate
  linarith only [he,mul_le_mul_of_nonneg_left (intercept R safe hk hs hw)
    (show (0:ℤ)≤k+1 by positivity)]

end Erdos176.Linear
