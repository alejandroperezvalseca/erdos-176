import Erdos176.Linear.Scale

/-! The complete columns at step k control the sum of the predicted signs. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable {R : Finset (ZMod k)} {σ : ZMod k → ℤ} {w : ZMod (k+1) → ℤ}

lemma cast_row (k b i : ℕ) :
    ((b+i*k:ℕ):ZMod (k+1)) = (b:ZMod (k+1))-i := by
  have he : (k:ZMod (k+1)) + 1 = 0 := by rw [← Nat.cast_succ,ZMod.natCast_self]
  have hi : (k:ZMod (k+1)) = -1 := eq_neg_of_add_eq_zero_left he
  rw [Nat.cast_add,Nat.cast_mul,hi,mul_neg,mul_one,sub_eq_add_neg]

lemma row_fit_sum (σ : ZMod k → ℤ) (w : ZMod (k+1) → ℤ) (ht : (t:ZMod k) ∈ R) :
    ap (k+1) (predict R σ w) t k = ∑ x, w x := by
  have he : (∑ i : ZMod (k+1), w ((t:ZMod (k+1))-i)) = ∑ i, w i :=
    Fintype.sum_equiv (Equiv.subLeft (t:ZMod (k+1))) _ _ (by intro i;rfl)
  rw [← he,← Grid.sum_range_cycle,ap]
  simp only [predict,cast_col,if_pos ht,cast_row]

lemma row_cost (safe : Safe (size k+m) k f) (hk : 1≤k) (hs : binary σ) (hw : binary w)
    (ht : t<m) (hr : (t:ZMod k) ∈ R) :
    |∑ x, w x| ≤ 2+2*(∑ c ∈ range (k+1),
      gap (f (t+c*k)) (predict R σ w (t+c*k))) := by
  have hv := row_fit_sum σ w hr
  rw [ap_succ] at hv
  have hh := abs_le.mp (safe.small t k hk (by unfold size;omega))
  have hg := abs_le.mp (column_gap safe.sign (predict_sign R hs hw) k t k)
  have he := predict_sign R hs hw (t+k*k)
  have hp := (gap_bounds (f (t+k*k)) (predict R σ w (t+k*k))).1
  rw [abs_le,sum_range_succ]
  omega

lemma word_sum (safe : Safe (size k+m) k f) (hk : 1≤k) (hs : binary σ) (hw : binary w)
    (hm : m≤k) (hb : ∀ t : ℕ, t<m → (t:ZMod k) ∈ R) :
    (m:ℤ)*|∑ x, w x| ≤ 2*m+2*errors k f (predict R σ w) := by
  have hu := sum_le_sum (s:=range m) fun t ht =>
    row_cost safe hk hs hw (mem_range.mp ht) (hb t (mem_range.mp ht))
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum,mul_comm (m:ℤ) 2] at hu
  refine hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by decide)))
  rw [errors,mul_comm k (k+1),← column_sums]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hm) fun _ _ _ =>
    sum_nonneg fun _ _ => (gap_bounds _ _).1

lemma full_total (safe : Safe (size k) k f) (hk : 4≤k) :
    |∑ b, totals k (k+1) f b| ≤ 5*((k:ℤ)+1) := by
  have hu := columns (k:=k) (g:=1) (b:=0) (r:=k+1) (s:=k+1) safe hk
    (by decide) (by decide) (by omega) (by simp) le_rfl
  simp only [mul_one,zero_add,Nat.cast_succ] at hu
  rw [← Grid.sum_range_cycle,mul_comm (5:ℤ)]
  refine le_trans (le_of_eq ?_) hu
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [totals,val_cast _ (mem_range.mp ht)]

lemma intercept [NeZero k] (R : Finset (ZMod k)) (safe : Safe (size k) k f) (hk : 4≤k)
    (hs : binary σ) (hw : binary w) :
    ((k:ℤ)+1)*|constantPart R σ| ≤
      5*((k:ℤ)+1)+2*errors k f (predict R σ w)+R.card*|∑ x, w x| := by
  have he := sum_le_sum (s:=univ) fun b _ => fit_error R safe.sign hs hw b
  have hu := (abs_sum_le_sum_abs _ _).trans he
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,miss_sum,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_succ] at hu
  have hp := abs_le.mp (full_total safe hk)
  have hn := mul_le_mul_of_nonneg_left (le_abs_self (∑ x, w x)) (Nat.cast_nonneg (α:=ℤ) R.card)
  have ht := mul_le_mul_of_nonneg_left (neg_le_abs (∑ x, w x)) (Nat.cast_nonneg (α:=ℤ) R.card)
  rw [abs_le] at hu
  conv => lhs;rw [← abs_of_nonneg (show 0 ≤ (k:ℤ)+1 by positivity),← abs_mul]
  rw [abs_le]
  constructor <;> linarith only [hu,hp,hn,ht]

end Erdos176.Linear
