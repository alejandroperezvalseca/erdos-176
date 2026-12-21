import Erdos176.Linear.Recovery

/-! Predict the word using one label on each pure column and a second label on mixed sites. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def label (k : ℕ) [NeZero k] (f : ℕ → ℤ) (t : ZMod k) :=
  vote (ap k f t.val k)

def predict (R : Finset (ZMod k)) (σ : ZMod k → ℤ) (w : ZMod (k+1) → ℤ) (x : ℕ) :=
  if (x:ZMod k) ∈ R then w x else σ x

def errors (k : ℕ) (f F : ℕ → ℤ) :=
  ∑ x ∈ range (k*(k+1)), gap (f x) (F x)

lemma predict_sign (R : Finset (ZMod k)) {σ : ZMod k → ℤ} {w : ZMod (k+1) → ℤ}
    (hs : binary σ) (hw : binary w) : Period.Signs (predict R σ w) := by
  intro x
  unfold predict
  split
  · exact hw _
  · exact hs _

lemma mix_estimate [NeZero k] (R : Finset (ZMod k)) (hf : Period.Signs f)
    (hk : 2≤k) (hr : k ≤ R.card*H) (hz : (H:ℤ)^13 * mass R f ≤ 50*(k:ℤ)^3) :
    (H:ℤ)^12*((∑ x ∈ range (k*(k+1)), mixedLoss R f x)-4*((k:ℤ)+1)) ≤ 100*(k:ℤ)^2 := by
  have he := mixed_errors R hf hk
  have ht : (k:ℤ) ≤ (R.card:ℤ)*H := by exact_mod_cast hr
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<R.card*(H:ℤ) by omega)
  linarith only [hz,mul_le_mul_of_nonneg_left he (show 0≤(H:ℤ)^13 by positivity),
    mul_le_mul_of_nonneg_left ht (sq_nonneg (k:ℤ))]

variable [NeZero k]

def pureLoss (R : Finset (ZMod k)) (f : ℕ → ℤ) (x : ℕ) :=
  if (x:ZMod k) ∈ R then 0 else gap (f x) (label k f x)

lemma pure_column (hf : Period.Signs f) (ht : t<k) (H : ℕ) :
    2*(H:ℤ)^12*(∑ c ∈ range (k+1), pureLoss (mixed k H f) f (t+c*k)) ≤
      k+2*(H:ℤ)^12 := by
  simp only [pureLoss,cast_col,label,val_cast t ht]
  by_cases hm : (t:ZMod k) ∈ mixed k H f
  · simp only [if_pos hm,sum_const_zero,mul_zero]
    positivity
  simp only [if_neg hm,sum_range_succ]
  rw [in_mixed,G,Nat.mod_eq_of_lt ht] at hm
  have hv := votes (range k) (fun c => f (t+c*k)) (fun _ => hf _)
  rw [card_range] at hv
  have hh := (gap_bounds (f (t+k*k)) (vote (ap k f t k))).2
  unfold ap at hm hh ⊢
  linarith only [hm,congrArg (fun x => (H:ℤ)^12 * x) hv,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ (H:ℤ)^12 by positivity)]

lemma pure_estimate (hf : Period.Signs f) (k H : ℕ) [NeZero k] :
    2*(H:ℤ)^12*(∑ x ∈ range (k*(k+1)), pureLoss (mixed k H f) f x) ≤
      (k:ℤ)*(k+2*(H:ℤ)^12) := by
  have hh := sum_le_sum (s:=range k) fun t ht => pure_column hf (mem_range.mp ht) H
  rwa [← mul_sum,column_sums,mul_comm (k+1) k,sum_const,card_range,nsmul_eq_mul] at hh

lemma initial_size (R : Finset (ZMod k)) (hm : m≤k)
    (h : ∀ t : ℕ, t<m → (t:ZMod k) ∈ R) : m≤R.card := by
  have he : (range m).image (fun t : ℕ => (t:ZMod k)) ⊆ R := by
    intro b hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    exact h t (mem_range.mp ht)
  have hi : Set.InjOn (fun t : ℕ => (t:ZMod k)) (range m) := by
    intro i hi j hj hh
    exact cast_inj_lt i j (lt_of_lt_of_le (mem_range.mp hi) hm)
      (lt_of_lt_of_le (mem_range.mp hj) hm) hh
  simpa only [card_image_of_injOn hi,card_range] using card_le_card he

omit [NeZero k] in
lemma shorten (safe : Safe (size k+m) k f) : Safe (size k) k f :=
  ⟨safe.sign,fun a d hd ha => safe.small a d hd (by omega)⟩

theorem predict_errors (safe : Safe (size k+m) k f) (hk : 7≤k) (hH : 2≤H)
    (hl : H^100≤k) (hm : m≤k) (hx : k≤m*H) :
    (H:ℤ)^12 * errors k f
      (predict (mixed k H f) (label k f) (majority (mixed k H f) f)) ≤ 500*(k:ℤ)^2 := by
  let R := mixed k H f
  have hh := mass_bound (shorten safe) hk (by omega) hl
  have hb : m≤R.card := initial_size R hm fun _ ht => initial safe (by omega) hm hH ht
  have he := mix_estimate R safe.sign (by omega) (hx.trans (Nat.mul_le_mul_right H hb)) hh
  have hu := pure_estimate safe.sign k H
  have hd : errors k f (predict R (label k f) (majority R f)) =
      (∑ x ∈ range (k*(k+1)), mixedLoss R f x)+(∑ x ∈ range (k*(k+1)), pureLoss R f x) := by
    rw [errors,← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    by_cases ha : (a:ZMod k)∈R <;> simp [predict,mixedLoss,pureLoss,ha]
  have hv : (H:ℤ)^12≤k := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 1≤H) (by decide : 12≤100)).trans hl
  change (H:ℤ)^12 * errors k f (predict R (label k f) (majority R f)) ≤ _
  rw [hd]
  linarith only [he,hu,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℤ) k),
    hv,show (k:ℤ)≤(k:ℤ)^2 by exact_mod_cast Nat.le_self_pow (by decide : 2≠0) k,
    sq_nonneg (k:ℤ)]

end Erdos176.Linear
