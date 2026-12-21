import Erdos176.Sieve.Harmonic

/-! Three divisibility events cover each nonsquarefree odd product. -/
namespace Erdos176.Sieve
open Finset
variable {a b d e i j k m n p q r s t u x y z N X Y Z : ℕ}
set_option maxHeartbeats 850000

def paid (q a : ℕ) := if q ∣ a then inv a else 0
def loss (q a b : ℕ) :=
  paid (q*q) a * inv b + inv a * paid (q*q) b + paid q a * paid q b

lemma paid_pos (q a : ℕ) : 0 ≤ paid q a := by
  unfold paid
  split
  · exact inv_nonneg _
  · exact le_rfl

lemma loss_pos (q a b : ℕ) : 0≤loss q a b :=
  add_nonneg (add_nonneg (mul_nonneg (paid_pos _ _) (inv_nonneg _))
    (mul_nonneg (inv_nonneg _) (paid_pos _ _))) (mul_nonneg (paid_pos _ _) (paid_pos _ _))

lemma loss_covers (hp : Nat.Prime p) (hd : p*p ∣ a*b) :
    inv a*inv b ≤ loss p a b := by
  have hh : p*p ∣ a ∨ p*p ∣ b ∨ p ∣ a ∧ p ∣ b := by
    by_cases ha : p∣a
    · by_cases hb : p∣b
      · exact Or.inr (Or.inr ⟨ha,hb⟩)
      have hc := hp.coprime_iff_not_dvd.mpr hb
      exact Or.inl ((hc.mul_left hc).dvd_of_dvd_mul_right hd)
    have hc := hp.coprime_iff_not_dvd.mpr ha
    exact Or.inr (Or.inl ((hc.mul_left hc).dvd_of_dvd_mul_left hd))
  have h1 := mul_nonneg (paid_pos (p*p) a) (inv_nonneg b)
  have h2 := mul_nonneg (inv_nonneg a) (paid_pos (p*p) b)
  have h3 := mul_nonneg (paid_pos p a) (paid_pos p b)
  unfold loss
  rcases hh with ha|hb|⟨ha,hb⟩
  · rw [show paid (p*p) a=inv a from if_pos ha]
    linarith only [h2,h3]
  · rw [show paid (p*p) b=inv b from if_pos hb]
    linarith only [h1,h3]
  rw [show paid p a=inv a from if_pos ha,show paid p b=inv b from if_pos hb]
  linarith only [h1,h2]

lemma paid_sum (B q : ℕ) :
    (∑ a ∈ odds B, paid q a) ≤ inv q * harmonic B := by
  simpa only [paid,multiplesMass,sum_filter] using multiples_bound B q

lemma loss_bound (B q : ℕ) :
    (∑ a ∈ odds B, ∑ b ∈ odds B, loss q a b) ≤ 3*(harmonic B)^2*(inv q)^2 := by
  have hx := paid_sum B (q*q)
  rw [inv_mul] at hx
  have hu := mul_le_mul_of_nonneg_right hx (harmonic_pos B)
  have hv := mul_self_le_mul_self (sum_nonneg (s:=odds B) fun a _ => paid_pos q a) (paid_sum B q)
  unfold harmonic at *
  simp only [loss,sum_add_distrib,← sum_mul,← mul_sum]
  linarith only [hu,hv]

lemma inverse_sq (i : ℕ) :
    (inv (2*i+3))^2 ≤ (inv (i+1)-inv (i+1+1))/4 := by
  unfold inv
  push_cast
  have h0 : (0:ℚ)≤i := Nat.cast_nonneg _
  have h1 : (0:ℚ)<2*i+3 := by linarith
  have h2 : (0:ℚ)<i+1 := by linarith
  have h3 : (0:ℚ)<i+1+1 := by linarith
  field_simp
  linarith

lemma series (N : ℕ) :
    (∑ i ∈ range N, (inv (2*i+3))^2) ≤ 1/4 := by
  have hh := sum_le_sum (s:=range N) fun i _ => inverse_sq i
  simp only [div_eq_mul_inv,← sum_mul] at hh
  rw [sum_range_sub' (fun i => inv (i+1))] at hh
  rw [← div_eq_mul_inv] at hh
  have he : inv (0+1)=1 := by norm_num [inv]
  linarith only [hh,he,inv_nonneg (N+1)]

end Erdos176.Sieve
