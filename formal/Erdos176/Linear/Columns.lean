import Erdos176.Linear.Prediction

/-! Sum the predictions and the mistakes in each column modulo k+1. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable [NeZero k]
variable {R : Finset (ZMod k)} {σ : ZMod k → ℤ} {w : ZMod (k+1) → ℤ}

def constantPart (R : Finset (ZMod k)) (σ : ZMod k → ℤ) := ∑ x ∈ Rᶜ, σ x

lemma parts (R : Finset (ZMod k)) : (Rᶜ.card:ℤ)+R.card=k := by
  exact_mod_cast (show Rᶜ.card+R.card=k by rw [card_compl_add_card,ZMod.card])

lemma constant_bound (R : Finset (ZMod k)) (hs : binary σ) :
    |constantPart R σ| ≤ (Rᶜ.card:ℤ) := by
  have he (x : ZMod k) (_ : x ∈ Rᶜ) : |σ x| ≤ 1 := by
    rcases hs x with h|h <;> rw [h] <;> decide
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum he)

lemma fitted (R : Finset (ZMod k)) (σ : ZMod k → ℤ) (w : ZMod (k+1) → ℤ) (b : ZMod (k+1)) :
    totals k (k+1) (predict R σ w) b = constantPart R σ + R.card*w b := by
  let u (t : ZMod k) := if t ∈ R then w b else σ t
  have he : totals k (k+1) (predict R σ w) b = ∑ t, u t := by
    rw [← all_classes u b.val,totals,ap]
    simp only [u,predict,cast_col,ZMod.natCast_zmod_val]
  have hc : (∑ t ∈ Rᶜ, u t)=constantPart R σ := by
    exact sum_congr rfl fun t ht => if_neg (mem_compl.mp ht)
  have hr : (∑ t ∈ R, u t)=(R.card:ℤ)*w b := by
    have hh : (R.card:ℤ)*w b = ∑ _ ∈ R, w b := by rw [sum_const,nsmul_eq_mul]
    rw [hh]
    exact sum_congr rfl fun t ht => if_pos ht
  rw [he,← sum_add_sum_compl R u,hc,hr,add_comm]

def misses (k : ℕ) (f F : ℕ → ℤ) (b : ZMod (k+1)) :=
  ∑ i ∈ range k, gap (f (b.val+i*(k+1))) (F (b.val+i*(k+1)))

lemma misses_pos (k : ℕ) (f F : ℕ → ℤ) (b : ZMod (k+1)) :
    0 ≤ misses k f F b := sum_nonneg fun _ _ => (gap_bounds _ _).1

lemma miss_sum (k : ℕ) (f F : ℕ → ℤ) :
    (∑ b, misses k f F b) = errors k f F := by
  rw [← Grid.sum_range_cycle,errors,← column_sums]
  refine sum_congr rfl fun b hb => ?_
  rw [misses,val_cast _ (mem_range.mp hb)]

lemma column_gap (hf : Period.Signs f) {F : ℕ → ℤ} (hF : Period.Signs F) (k a d : ℕ) :
    |ap k f a d-ap k F a d| ≤ 2*∑ i ∈ range k, gap (f (a+i*d)) (F (a+i*d)) := by
  rw [ap,ap,← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (gap_abs (hf _) (hF _)).le)

lemma fit_error (R : Finset (ZMod k)) (hf : Period.Signs f) (hs : binary σ) (hw : binary w)
    (b : ZMod (k+1)) :
    |totals k (k+1) f b - (constantPart R σ+R.card*w b)| ≤
      2*misses k f (predict R σ w) b := by
  rw [← fitted]
  exact column_gap hf (predict_sign R hs hw) k b.val (k+1)

lemma errors_nonneg (k : ℕ) (f F : ℕ → ℤ) :
    0 ≤ errors k f F := sum_nonneg fun _ _ => (gap_bounds _ _).1

end Erdos176.Linear
