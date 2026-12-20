import Erdos176.Boost.Estimate

/-! Exact summation in d. A polynomial primitive and the three residue classes
replace the last integration estimate in the written argument. -/
namespace Erdos176.Boost
open Finset

def poly (q y : ℤ) := 5616*y^5 + y^4*(14040-4275*q) +
  y^3*(-46020*q^2-8550*q+9360)+y^2*(45630*q^3-139230*q^2-4275*q)+
  y*(45630*q^3-93210*q^2-936)

lemma poly_step (q y : ℤ) :
    poly q (y+1) = poly q y + 60*((y+1)*core q (y+1)) := by
  unfold poly core
  ring

lemma exact_poly (q D : ℕ) :
    60 * (∑ d ∈ range (D+1), (d:ℤ)*core q d) = poly q D := by
  induction D with
  | zero => simp [poly]
  | succ D ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ,poly_step]

lemma lower_poly (q : ℕ) : 30*(217*(q:ℤ)^5-4000*(q:ℤ)^4) ≤ poly q (2*q/3:ℕ) := by
  have hh : ∃ m : ℕ, q=3*m ∨ q=3*m+1 ∨ q=3*m+2 := ⟨q/3,by omega⟩
  obtain ⟨m,hm⟩ := hh
  rcases hm with he|he|he
  · rw [show 2*q/3=2*m by omega,he]
    push_cast
    cases m with
    | zero => norm_num [poly]
    | succ m =>
      rw [Nat.cast_succ]
      unfold poly
      have h : 0 ≤ 7182*((m:ℤ)+1)^5 + 7191180*((m:ℤ)+1)^4 -
          1654200*((m:ℤ)+1)^3 - 1872*((m:ℤ)+1) := by
        ring_nf
        positivity
      linarith only [h]
  · rw [show 2*q/3=2*m by omega,he]
    push_cast
    unfold poly
    have h : 0 ≤ 7182*(m:ℤ)^5 + 7205310*(m:ℤ)^4 + 9876720*(m:ℤ)^3 +
        5205420*(m:ℤ)^2 + 1245318*(m:ℤ)+113490 := by positivity
    linarith only [h]
  · rw [show 2*q/3=2*m+1 by omega,he]
    push_cast
    unfold poly
    have h : 0 ≤ 7182*(m:ℤ)^5 + 7216200*(m:ℤ)^4 + 18646500*(m:ℤ)^3 +
        18222300*(m:ℤ)^2 + 7980108*(m:ℤ)+1321800 := by positivity
    linarith only [h]

lemma aggregate (q : ℕ) (hq : 40 ≤ q) (f : ℕ → ℤ) (hf : ∀ i, f i ^ 2 = 1) :
    (q:ℤ)^3*(217*(q:ℤ)^5-4000*(q:ℤ)^4) ≤ 14040*budget (cutoff q) q f := by
  let D := 2*q/3
  have hD : D+1 ≤ cutoff q := by unfold D cutoff; omega
  have h : (q:ℤ)^3*(∑ d ∈ range (D+1), (d:ℤ)*core q d) ≤
      7020*budget (cutoff q) q f := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (range_mono hD) (fun d _ _ => section_nonneg (cutoff q) q f d)) (by decide))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro d hd
    by_cases h : d=0
    · simp only [h,Nat.cast_zero,zero_mul,mul_zero]
      exact mul_nonneg (by decide) (section_nonneg _ _ _ _)
    rw [mem_range] at hd
    rw [← mul_assoc]
    exact at_length q d hq (by omega) (by unfold D at hd;omega) f hf
  have h1 : 30*(217*(q:ℤ)^5-4000*(q:ℤ)^4) ≤
      60 * (∑ d ∈ range (D+1), (d:ℤ)*core q d) := by
    rw [exact_poly];exact lower_poly q
  linarith only [h,mul_le_mul_of_nonneg_left h1 (show 0 ≤ (q:ℤ)^3 by positivity)]

lemma strict_gap (q : ℤ) (hq : 40 ≤ q) :
    14040 * (q*(q-40)*(q*(39*q+156))^3) <
      3840000 * (q^3*(217*q^5-4000*q^4)) := by
  have h0 : 0 < q := by omega
  have h : 0 < q^4*(441240*q^4+7959485280*q^3+359786344320*q^2+
      1545748738560*q+2132067225600) := by positivity
  linarith only [h]

lemma budget_limit (n q : ℤ) (T S : ℤ) (hq : 40 ≤ q) (hn : 0 < n) (ht : 0 ≤ T)
    (hu : 20*n ≤ q*(39*q+156)) (hd : 6*T=n^3-n)
    (he : 80*S ≤ (q^2-40*q-20)*T) :
    3840000*S ≤ q*(q-40)*(q*(39*q+156))^3 := by
  have h0 : 0 ≤ q := by omega
  have h1 : 480*S ≤ q*(q-40)*n^3 := by
    have h2 : 0 ≤ q*(q-40)*n := mul_nonneg
      (mul_nonneg h0 (by omega)) hn.le
    linarith only [he,ht,h2,congrArg (fun z : ℤ => q*(q-40)*z) hd]
  have h2 : (20*n)^3 ≤ (q*(39*q+156))^3 :=
    pow_le_pow_left₀ (by omega) hu _
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ q*(q-40) by
    exact mul_nonneg h0 (by omega))]

theorem improved (q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℤ) (hf : ∀ i, f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+q*d < cutoff q ∧ 2 ≤ |ap (q+1) f a d| := by
  let n := cutoff q
  have hn : 2 ≤ n := by unfold n cutoff;omega
  by_contra hb
  have hs : ∀ a d : ℕ, 0 < a → 0 < d → a+q*d<n → ap (q+1) f a d ^ 2 ≤ 1 := by
    intro a d ha hd ha'
    have h : |ap (q+1) f a d| < 2 := lt_of_not_ge fun h => hb ⟨a,d,ha,hd,ha',h⟩
    rw [abs_lt] at h
    have h1 : -1 ≤ ap (q+1) f a d := by omega
    have h2 : ap (q+1) f a d ≤ 1 := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have he := budget_upper n q (by omega) hq f hf hs
  have h1 : 39*(q:ℤ)^2 + 120*q + 40 ≤ 20*n := by
    have h : 39*q^2+120*q+40 ≤ 20*n := by unfold n cutoff;omega
    exact_mod_cast h
  have he' : 80*budget n q f ≤ ((q:ℤ)^2-40*q-20)*diagonal n := by
    linarith only [he,mul_le_mul_of_nonneg_right h1 (diag_nonneg n)]
  have hq' : 40 ≤ q := by
    by_contra hu
    have ha : (q:ℤ)^2-40*q-20 < 0 := by
      nlinarith [show (q:ℤ)<40 by omega]
    have ht : 0 < diagonal n := by
      have hh : (2:ℤ) ≤ n := by omega
      have hh' : 0 < (n:ℤ)*((n:ℤ)-1)*((n:ℤ)+1) := by
        have : 0 < (n:ℤ)-1 := by omega
        positivity
      linarith only [hh',diag_mass n]
    linarith only [he',budget_nonneg n q f,mul_neg_of_neg_of_pos ha ht]
  have hu : 20*(n:ℤ) ≤ q*(39*q+156:ℤ) := by
    have h : 20*n ≤ 39*q^2+120*q+59 := by unfold n cutoff;omega
    have h' : (20:ℤ)*n ≤ 39*(q:ℤ)^2+120*q+59 := by exact_mod_cast h
    linarith only [h',show (40:ℤ) ≤ q by omega]
  have h2 := budget_limit n q (diagonal n) (budget n q f) (by omega) (by omega)
    (diag_nonneg n) hu (diag_mass n) he'
  have h3 := aggregate q hq' f hf
  have h4 := strict_gap q (by omega)
  unfold n at h2
  linarith only [h2,h3,h4]

end Erdos176.Boost
