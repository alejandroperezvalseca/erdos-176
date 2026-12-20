import Erdos176.Scale

/-! Sufficient integer conditions on the length for the dyadic argument. -/
namespace Erdos176.Many

lemma large_amount (q R : ℕ) (hq : 2 ≤ q) (hr : 0 < R) :
    (R:ℤ)*diagonal (q*R) < 2*amount (q*R) q := by
  unfold amount
  linarith only [strict_mass q R hq hr]

lemma cap_small (q k R h : ℕ) (hq : 2 ≤ q) (hr : 0 < R)
    (h1 : 8*h ≤ k) (h2 : 48*h*k^2 ≤ R^2) :
    2*(h:ℤ)*cap (q*R) q k ≤ k*amount (q*R) q := by
  let T := diagonal (q*R)
  let A := amount (q*R) q
  let D := T - diagonal (q*R-q)
  have ht : 0 ≤ T := diag_nonneg _
  have ha : (R:ℤ)*T < 2*A := large_amount q R hq hr
  have ha0 : 0 ≤ A := by
    linarith only [ha,mul_nonneg (Int.natCast_nonneg R) ht]
  have hd : (R:ℤ)*D ≤ 3*T := by
    have hu := diag_diff (q*R) q (by omega) (Nat.le_mul_of_pos_right _ hr)
    rw [Nat.cast_mul] at hu
    apply le_of_mul_le_mul_left _ (show (0:ℤ)<q by omega)
    unfold D T
    linarith only [hu]
  have hh : 48*(h:ℤ)*(k:ℤ)^2 ≤ (R:ℤ)^2 := by exact_mod_cast h2
  have he : 8*(h:ℤ)*(k:ℤ)^3*D ≤ k*A := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ)<2*R by omega)
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 16*(h:ℤ)*(k:ℤ)^3 by positivity),
      mul_le_mul_of_nonneg_right hh (show 0 ≤ (k:ℤ)*T by positivity),
      mul_le_mul_of_nonneg_left ha.le (show 0 ≤ (k:ℤ)*R by positivity)]
  change 2*(h:ℤ)*(2*A+2*(k:ℤ)^3*D) ≤ (k:ℤ)*A
  linarith only [he,mul_le_mul_of_nonneg_right (show 8*(h:ℤ) ≤ k by omega) ha0]

theorem many_shifts (k t L R : ℕ) (hL : 0 < L) (hr : 0 < R)
    (ht : t^2 ≤ k) (ht' : k < (t+1)^2) (hh : 3*2^L ≤ t)
    (hb : 48*2^L*k^2 ≤ R^2) (hR : 32*k*(k-1) ≤ L*t*R)
    (f : ℕ → ℤ) (hf : ∀ i, f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d < (k+2^L)*R ∧
      (k:ℤ) < ap k f a d ^ 2 := by
  let q := k+2^L
  let n := q*R
  have h0 : 0 < 2^L := by positivity
  have hu : 8*2^L ≤ k := by nlinarith
  have hk : 2 ≤ k := by omega
  have hq : 2 ≤ q := by unfold q; omega
  have hn : q ≤ n := Nat.le_mul_of_pos_right _ hr
  by_contra h
  have hs : Small n k f := by
    intro a d ha hd hl
    exact le_of_not_gt fun h' => h ⟨a,d,ha,hd,hl,h'⟩
  have hc : ∀ h : ℕ, h ≤ 2^L → 2*(h:ℤ)*cap n q k ≤ k*amount n q := by
    intro h hh'
    apply cap_small q k R h hq hr (by omega)
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 48 hh')) hb
  have h1 := necessary n q k t L (by omega) hn hk ht ht' hh (le_refl _) (by omega) hc f hf hs
  have h2 : (R:ℤ)*diagonal n < 2*amount n q := large_amount q R hq hr
  have h3 : 32*(k:ℤ)*(k-1 : ℤ) ≤ (L:ℤ)*t*R := by
    have hm : 32*(k:ℤ)*((k-1 : ℕ):ℤ) ≤ (L:ℤ)*t*R := by exact_mod_cast hR
    rwa [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] at hm
  have ht0 : 0 < t := by omega
  linarith only [h1, mul_lt_mul_of_pos_left h2 (show 0 < (L:ℤ)*t by positivity),
    mul_le_mul_of_nonneg_right h3 (diag_nonneg n)]

lemma scales_sq (L : ℕ) : L^2 ≤ 2*2^L := by
  induction L with
  | zero => decide
  | succ L ih =>
    by_cases h : L < 3
    · rcases (show L=0 ∨ L=1 ∨ L=2 by omega) with rfl|rfl|rfl <;> decide
    rw [pow_succ 2 L]
    nlinarith

lemma long_enough (k t L R : ℕ) (hh : 3*2^L ≤ t) (ht : k < (t+1)^2)
    (hl : 32*k*(t+2) ≤ L*R) :
    48*2^L*k^2 ≤ R^2 ∧ 32*k*(k-1) ≤ L*t*R := by
  constructor
  · have h1 : 96*k*2^L ≤ L*R := by
      have h := Nat.mul_le_mul_left (32*k) (show 3*2^L ≤ t+2 by omega)
      linarith only [h,hl]
    have h2 := Nat.pow_le_pow_left h1 2
    have h3 := Nat.mul_le_mul_right (R^2) (scales_sq L)
    apply le_of_mul_le_mul_left _ (show 0 < 2*2^L by positivity)
    linarith only [h2,h3,show 0 ≤ k^2*(2^L)^2 by positivity]
  · have hk : k-1 ≤ t*(t+2) := by
      have h1 : k ≤ t*(t+2)+1 := by nlinarith
      omega
    linarith only [Nat.mul_le_mul_left (32*k) hk,Nat.mul_le_mul_left t hl]

end Erdos176.Many
