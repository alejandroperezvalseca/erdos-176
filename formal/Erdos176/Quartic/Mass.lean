import Erdos176.Quartic.Weight

/-! Exact summation of the fourth-degree weights by two polynomial differences. -/
namespace Erdos176.Quartic
open Finset
set_option maxHeartbeats 1500000

def U (n t : ℤ) := (10*n^2-5*n*t)*(t^3-t)+t^5-t
def potential (n t : ℤ) := 5*t*U n t - (n-t)*(5*n-2*t)*t^4

lemma row_mass (n q d : ℕ) :
    30 * ∑ a ∈ range n, weight n q (a,d) = U n (n-q*d:ℕ) := by
  let m := n-q*d
  have he : ∑ a ∈ range n, weight n q (a,d) = ∑ a ∈ range m, weight n q (a,d) := by
    symm
    apply sum_subset (range_mono (Nat.sub_le n (q*d)))
    intro a ha h
    rw [mem_range] at ha
    simp only [mem_range] at h
    simp [weight,wt, show n-(a+q*d)=0 by omega]
  rw [he, mul_sum]
  let g (j : ℕ) := let a := (j:ℤ); let t := (m:ℤ)
                   a*(a-1)*(5*((n:ℤ)^2+n*q*d)*(3*t-2*a+1) +
                     (6*a^3-15*a^2*t-9*a^2+10*a*t^2+15*a*t+a-5*t^2+1))
  have e : ∀ a ∈ range m, 30 * weight n q (a,d) = g (a+1) - g a := by
    intro a ha
    rw [mem_range] at ha
    have hc : ((n-(a+q*d) : ℕ) : ℤ) = (m : ℤ) - a := by unfold m at *; omega
    simp only [weight,wt,g,hc,Nat.cast_add,Nat.cast_one]
    ring
  rw [sum_congr rfl e, sum_range_sub]
  by_cases hn : q*d ≤ n
  · simp only [g,m,Nat.cast_zero,U,Nat.cast_sub hn,Nat.cast_mul]
    ring
  simp [g,m,Nat.sub_eq_zero_of_le (le_of_not_ge hn),U]

lemma diag_mass (n : ℕ) : 30 * diag n = U n n := by
  simpa only [diag,zero_mul, Nat.sub_zero] using row_mass n 0 0

lemma full_step (n q t : ℤ) (hq : 2 ≤ q) (hqt : q ≤ t) (ht : t ≤ n) :
    potential n t - potential n (t-q) < 9*q*(U n t+U n (t-q)) := by
  obtain ⟨a,ha⟩ : ∃ a : ℤ, n = t+a ∧ 0 ≤ a := ⟨n-t, by omega⟩
  obtain ⟨z,hz⟩ : ∃ z : ℤ, t = q+z ∧ 0 ≤ z := ⟨t-q, by omega⟩
  obtain ⟨r,hr⟩ : ∃ r : ℤ, q = 2+r ∧ 0 ≤ r := ⟨q-2, by omega⟩
  rw [← sub_pos,ha.1,hz.1,hr.1]
  obtain ⟨_,ha'⟩ := ha
  obtain ⟨_,hz'⟩ := hz
  obtain ⟨_,hr'⟩ := hr
  unfold potential U
  ring_nf
  positivity

lemma step (n q t : ℕ) (hq : 2 ≤ q) (ht : t ≤ n) (hu : 0 ≤ U n t) :
    potential n t - potential n (t-q:ℕ) ≤ 9*q*(U n t+U n (t-q:ℕ)) := by
  by_cases h : q ≤ t
  · rw [Nat.cast_sub h]
    exact (full_step n q t (by omega) (by omega) (by omega)).le
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
  have h0 : U n 0 = 0 := by simp [U]
  unfold potential
  rw [h0]
  have h1 := mul_nonneg (show (0:ℤ) ≤ 9*q-5*t by omega) hu
  have h2 : (0:ℤ) ≤ ((n:ℤ)-t)*(5*n-2*t)*(t:ℤ)^4 :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) (by positivity)
  linarith only [h1,h2]

lemma mass_strict (n q : ℕ) (hq : 2 ≤ q) (hn : q ≤ n) :
    5*(n:ℤ)*diag n < 9*q*(2*mass n q-diag n) := by
  let v (d : ℕ) := n-q*d
  let P (d : ℕ) := -potential n (v d)
  let M (d : ℕ) := U n (v d)
  have he : ∀ d ∈ range n, P (d+1)-P d ≤ 9*q*(M d+M (d+1)) := by
    intro d _
    have h : 0 ≤ U n (v d) := by
      unfold v
      rw [← row_mass]
      exact mul_nonneg (by decide) (sum_nonneg fun _ _ => weight_nonneg _ _ _)
    have ee : v (d+1)=v d-q := by simp only [v,Nat.mul_succ]; omega
    simp only [P,M,ee,neg_sub_neg]
    exact step n q (v d) hq (Nat.sub_le _ _) h
  have hl : ∃ d ∈ range n, P (d+1)-P d < 9*q*(M d+M (d+1)) := by
    refine ⟨0,mem_range.mpr (by omega),?_⟩
    simp only [P,M,v,Nat.mul_zero,Nat.sub_zero,Nat.zero_add,Nat.mul_one,neg_sub_neg,Nat.cast_sub hn]
    exact full_step n q n (by omega) (by omega) le_rfl
  have hh := sum_lt_sum he hl
  have hn' : v n = 0 := Nat.sub_eq_zero_of_le (Nat.le_mul_of_pos_left n (by omega))
  have m0 : M 0 = 30*diag n := by simp [M,v,diag_mass]
  have mn : M n = 0 := by simp [M,hn',U]
  have h0 : P 0 = -5*(n:ℤ)*(30*diag n) := by simp [P,v,potential,diag_mass,neg_mul]
  have hN : P n = 0 := by simp [P,hn',potential]
  have hM : (∑ d ∈ range n, M d) = 30*mass n q := by
    simp only [mass,box,sum_product]
    rw [sum_comm,mul_sum]
    simp only [row_mass,M,v]
  have hM' := sum_range_sub M n
  rw [sum_sub_distrib,hM,mn,m0] at hM'
  rw [sum_range_sub,hN,h0,← mul_sum,sum_add_distrib,hM] at hh
  linarith only [hh,congrArg (fun z : ℤ => q*z) hM']

end Erdos176.Quartic
#print axioms Erdos176.Quartic.mass_strict
