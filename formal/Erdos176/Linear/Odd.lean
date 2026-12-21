import Erdos176.Linear.Columns

/-! An odd divisor prevents a single label from predicting almost every site. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable [NeZero k]
variable {R : Finset (ZMod k)} {σ : ZMod k → ℤ} {w : ZMod (k+1) → ℤ}

lemma absolute {x : ℤ} (hx : sign x) : |x|=1 := by
  rcases hx with rfl|rfl <;> decide

lemma odd_fit (R : Finset (ZMod k)) (hf : Period.Signs f)
    (hs : binary σ) (hw : binary w) (b : ZMod (k+1)) :
    |(k:ℤ)*w b-totals k (k+1) f b| ≤
      2*misses k f (predict R σ w) b + 2*Rᶜ.card := by
  have he := abs_le.mp (fit_error R hf hs hw b)
  have hc := abs_le.mp (constant_bound R hs)
  have ha := parts R
  rw [abs_le]
  rcases hw b with h|h <;> rw [h] at he ⊢ <;> simp only [mul_neg,mul_one] at he ⊢ <;> omega

lemma odd_row (R : Finset (ZMod k)) (safe : Safe (size k) k f) (hk : 4≤k)
    (hs : binary σ) (hw : binary w) (hr : 2≤r) (ho : r%2=1)
    (hg : 0<g) (hp : r*g=k+1) (b : ZMod (k+1)) :
    (k:ℤ) ≤ 5*r+2*r*(Rᶜ.card:ℤ) + 2*(∑ i ∈ range r,
      misses k f (predict R σ w) (b+i*(g:ZMod (k+1)))) := by
  let u (i : ℕ) := b+i*(g:ZMod (k+1))
  have ho' := Period.sum_parity (f:=fun i => w (u i)) (fun _ => hw _) r 0 1
  simp only [ap,mul_one,zero_add] at ho'
  have hn : (1:ℤ) ≤ |∑ i ∈ range r, w (u i)| := by
    have hh := le_abs_self (∑ i ∈ range r, w (u i))
    have ht := neg_le_abs (∑ i ∈ range r, w (u i))
    omega
  have hm := sum_le_sum (s:=range r) (fun i _ => odd_fit R safe.sign hs hw (u i))
  have he := (abs_sum_le_sum_abs _ _).trans hm
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at he
  have hh := orbit_bound safe hk le_rfl hr hg hp b
  have ht := abs_add_le ((k:ℤ)*(∑ i ∈ range r, w (u i)) -
      ∑ i ∈ range r, totals k (k+1) f (u i)) (∑ i ∈ range r, totals k (k+1) f (u i))
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at ht
  dsimp only [u] at he ht hn
  linarith only [he,ht,hh,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℤ) k)]

lemma shift_right [NeZero p] (F : ZMod p → ℤ) (b : ZMod p) :
    (∑ i, F (i+b)) = ∑ i, F i :=
  Fintype.sum_equiv (Equiv.addRight b) _ _ (by intro i;rfl)

lemma odd_total (R : Finset (ZMod k)) (safe : Safe (size k) k f) (hk : 4≤k)
    (hs : binary σ) (hw : binary w) (hr : 2≤r) (ho : r%2=1)
    (hd : r ∣ k+1) :
    ((k:ℤ)+1)*k ≤ (r:ℤ)*(((k:ℤ)+1)*(5+2*(Rᶜ.card:ℤ))+2*errors k f (predict R σ w)) := by
  obtain ⟨g,hg⟩ := hd
  have hu : 0<g := by by_contra! h;rw [show g=0 by omega,mul_zero] at hg;omega
  have he := sum_le_sum (s:=univ) fun b _ => odd_row R safe hk hs hw hr ho hu hg.symm b
  rw [sum_add_distrib,← mul_sum,sum_comm (s:=univ) (t:=range r)] at he
  simp only [shift_right,miss_sum,sum_const,card_univ,ZMod.card,card_range,nsmul_eq_mul,
    Nat.cast_succ] at he
  linarith only [he]

end Erdos176.Linear
