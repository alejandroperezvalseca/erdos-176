import Erdos176.Period.Double

/-! No period up to 2k other than k+1 is possible. -/
namespace Erdos176.Period
open Finset
variable {T k : ℕ} {f : ℕ → ℤ}

lemma excess (ht : 0 < T) (hc : Cyclic T f) (hs : Signs f)
    (B : ℕ → ℤ) (hb : 0 ≤ B 0)
    (hu : ∀ d ∈ range T, 0 < d → line T k f d ≤ (T:ℤ) + B d) :
    (T:ℤ)*(k-1)*(T-k-1) ≤ ∑ d ∈ range T, B d := by
  have he : energy T k f ≤ ∑ d ∈ range T,
      ((T:ℤ) + (if d=0 then (T:ℤ)*((k:ℤ)^2-1) else 0) + B d) := by
    apply sum_le_sum
    intro d hd
    by_cases h : d=0
    · subst d
      have hh (a : ℕ) : ap k f a 0 ^ 2 = (k:ℤ)^2 := by
        simp [ap,mul_pow,hs.sq]
      simp only [line,hh,sum_const,card_range,nsmul_eq_mul,if_true]
      linarith only [hb]
    rw [if_neg h,add_zero]
    exact hu d hd (by omega)
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq',
    mem_range,if_pos ht] at he
  linarith only [energy_lower ht hc hs k,he]

lemma not_double (hk : 7 ≤ k) (ho : k%2=1)
    (hc : Cyclic (2*k) f) (hs : Signs f) (hv : Avoids k f) : False := by
  let R := (2*(k:ℤ)-4)*((k:ℤ)^2-1)
  let B (d : ℕ) := if d=k then R else 0
  have hz : 0 ≤ B 0 := by simp [B,show 0 ≠ k by omega]
  have h : ((2*k:ℕ):ℤ)*(k-1)*(((2*k:ℕ):ℤ)-k-1) ≤ ∑ d ∈ range (2*k), B d := by
    apply excess (by omega) hc hs B hz
    intro d hd hd'
    rw [mem_range] at hd
    by_cases he : d=k
    · subst d
      simp only [B,R,if_true,Nat.cast_mul,Nat.cast_ofNat]
      have h := double_last (by omega) hc hs hv
      linarith only [h]
    rw [show B d = 0 by simp [B,he],add_zero]
    have h1 (e : ℕ) (h0 : 0 < e) (h2 : e < k) : line (2*k) k f e ≤ ((2*k:ℕ):ℤ) := by
      by_cases h3 : e=k-1
      · rw [h3]
        exact double_penultimate (by omega) ho hc hv
      exact short_bound le_rfl hv e h0 (by omega)
    by_cases h2 : d < k
    · exact h1 _ hd' h2
    rw [reverse_line (by omega) hc (2*k-d) d (by omega)]
    exact h1 _ (by omega) (by omega)
  simp only [B,sum_ite_eq',mem_range,if_pos (show k < 2*k by omega)] at h
  unfold R at h
  push_cast at h
  linarith only [h,show (7:ℤ) ≤ k by omega]

lemma not_ends (hk : 7 ≤ k) (hl : 2*k-2 ≤ T) (hu : T < 2*k)
    (hc : Cyclic T f) (hs : Signs f) (hv : Avoids k f) : False := by
  let B (d : ℕ) := (if d=k-1 then 8*(T:ℤ) else 0) +
      (if d=T-(k-1) then 8*(T:ℤ) else 0)
  have hz (d : ℕ) : 0 ≤ B d := by unfold B;split_ifs <;> positivity
  have he : (T:ℤ)*(k-1)*(T-k-1) ≤ ∑ d ∈ range T, B d := by
    apply excess (by omega) hc hs B (hz 0)
    intro d hd hd'
    rw [mem_range] at hd
    have hh := end_bound (by omega) hu.le hs hv
    have h1 := hz d
    by_cases h : d+2 ≤ k
    · exact le_trans (short_bound hu.le hv _ hd' h) (le_add_of_nonneg_right h1)
    by_cases h2 : T-d+2 ≤ k
    · rw [reverse_line (by omega) hc (T-d) d (by omega)]
      exact le_trans (short_bound hu.le hv _ (by omega) h2) (le_add_of_nonneg_right h1)
    have h3 : 8*(T:ℤ) ≤ B d := by unfold B;split_ifs <;> omega
    by_cases h4 : d=k-1
    · rw [h4] at h3 ⊢
      linarith only [h3,hh]
    rw [reverse_line (by omega) hc (k-1) d (by omega)]
    linarith only [h3,hh]
  simp only [B,sum_add_distrib,sum_ite_eq',mem_range,if_pos (show k-1 < T by omega),
    if_pos (show T-(k-1) < T by omega)] at he
  have h1 : (16:ℤ) < ((k:ℤ)-1)*((T:ℤ)-k-1) := by
    have hh : (6:ℤ) ≤ (k:ℤ)-1 := by omega
    have hh' : (4:ℤ) ≤ (T:ℤ)-k-1 := by omega
    nlinarith
  linarith only [he,mul_lt_mul_of_pos_left h1 (show (0:ℤ) < T by omega)]

theorem size (hk : 7 ≤ k) (ho : k%2=1) (ht : 0 < T) (hu : T ≤ 2*k)
    (hc : Cyclic T f) (hs : Signs f) (hv : Avoids k f) : T = k+1 := by
  have hl := too_short (by omega) ht hc hs hv
  by_cases h : T=2*k
  · subst T
    exact (not_double hk ho hc hs hv).elim
  by_cases h' : 2*k-2 ≤ T
  · exact (not_ends hk h' (by omega) hc hs hv).elim
  have hh : (T:ℤ)*(k-1)*(T-k-1) ≤ ∑ _ ∈ range T, (0:ℤ) := by
    apply excess ht hc hs (fun _ => 0) le_rfl
    intro d hd hd'
    rw [mem_range] at hd
    rw [add_zero]
    by_cases h2 : d+2 ≤ k
    · exact short_bound hu hv d hd' h2
    rw [reverse_line (by omega) hc (T-d) d (by omega)]
    exact short_bound hu hv (T-d) (by omega) (by omega)
  simp only [sum_const_zero] at hh
  by_contra hb
  have : 0 < (T:ℤ)*(k-1)*(T-k-1) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  exact (not_lt_of_ge hh) this

end Erdos176.Period
