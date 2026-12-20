import Erdos176.Blocks
namespace Erdos176
open Finset

/-- At the two end slots, the coefficient counts intervals containing exactly this
piece of the residue class. -/
def coeff (n k : ℕ) (x : ℕ × ℕ) : ℤ :=
  wt n k x - extWt n k 1 0 x - extWt n k 1 k x + extWt n k 2 (0+k) x

lemma parts (n k : ℕ) (hk : 1 ≤ k) (F : ℕ × ℕ → ℤ) :
    ∑ x ∈ box n, coeff n k x * F x =
    ∑ x ∈ box n, wt n k x * diff F 0 k x := by
  simp only [coeff,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
  rw [shift n k 1 0 hk (by omega), shift n k 1 k hk (by omega),
    shift n k 2 (0+k) hk (by omega)]
  simp only [diff,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]

lemma coeff_support (n k : ℕ) (x : ℕ × ℕ) (h : coeff n k x ≠ 0) : wt n k x ≠ 0 := by
  intro he
  have he' (c b : ℕ) : extWt n k c b x = 0 := by
    by_contra hn
    obtain ⟨hl,hr⟩ := ext_support hn
    unfold wt at he
    have h1 : (0:ℤ) < x.1 := by omega
    have h2 : (0:ℤ) < ((n-(x.1+k*x.2) : ℕ):ℤ) := by omega
    exact (mul_pos h1 h2).ne' he
  simp [coeff,he,he'] at h

lemma coeff_mass (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    ∑ x ∈ box n, coeff n k x = diagonal n - diagonal (n-k) := by
  have h : 0 < n := by omega
  have hz : (∑ x ∈ box n, wt n k x * (if x.2=1 then (1:ℤ) else 0)) = diagonal (n-k) := by
    have he : (∑ x ∈ box n, wt n k x * (if x.2=1 then (1:ℤ) else 0)) =
        ∑ a ∈ range n, wt n k (a,1) := by
      by_cases hg : 1 < n
      · simp [box, sum_product, hg]
      · have : n=1 := by omega
        subst n
        simp [box,wt,show 1-k=0 by omega]
    rw [he]
    have e := single_mass n k 1
    rw [Nat.mul_one] at e
    have g := diag_mass (n-k)
    linarith
  have e : ∀ x : ℕ × ℕ, diff (fun _ => 1) 0 k x =
      (if x.2=0 then (1:ℤ) else 0) - (if x.2=1 then (1:ℤ) else 0) := by
    intro x
    simp only [diff]
    split_ifs <;> omega
  have v := parts n k hk (fun _ => 1)
  simp only [e,mul_sub,sum_sub_distrib,mul_one] at v
  rwa [zero_mass n k h,hz] at v

/-- The second moment of the number of terms in an interval and residue class. -/
def amount (n k : ℕ) : ℤ := 2 * total n k - diagonal n

lemma count_sq (n k : ℕ) (hk : 1 ≤ k) (hn : 0 < n) :
    ∑ x ∈ box n, coeff n k x * ((x.2:ℤ)+1)^2 = amount n k := by
  have he : ∀ x : ℕ × ℕ, diff (fun x => ((x.2:ℤ)+1)^2) 0 k x =
      2 - (if x.2=0 then (1:ℤ) else 0) := by
    intro x
    obtain ⟨a,_|_|d⟩ := x
    · simp [diff]
    · norm_num [diff]
    · simp only [diff, Nat.succ_ne_zero, if_false, if_pos (show 1 ≤ d+2 by omega),
        if_pos (show 2 ≤ d+2 by omega), Nat.add_sub_cancel,
        show d+1+1-2=d by omega, Nat.cast_add,Nat.cast_one]
      ring
  have v := parts n k hk (fun x => ((x.2:ℤ)+1)^2)
  simp only [he,mul_sub,sum_sub_distrib] at v
  rw [zero_mass n k hn, ← sum_mul, mul_comm _ (2:ℤ)] at v
  exact v

lemma diff_sq (n k : ℕ) (hk : 1 ≤ k) (hn : 0 < n) (f : ℕ → ℤ)
    (hf : ∀ t, f t ^ 2 = 1) :
    ∑ x ∈ box n, coeff n k x * square f 0 k x = amount n k - variation n k f := by
  have v := parts n k hk (square f 0 k)
  have he : ∀ x, diff (square f 0 k) 0 k x =
      2 - (if x.2=0 then (1:ℤ) else 0) - edge k f x := by
    intro x
    rw [expand f 0 k (by omega)]
    by_cases h : x.2=0
    · simp [prodPair,edge,h,hf]
    · simp only [prodPair,edge,if_neg h,Nat.zero_mul,Nat.add_zero]
      nlinarith only [hf x.1,hf (x.1+k*x.2)]
  simp only [he,mul_sub,sum_sub_distrib] at v
  rw [zero_mass n k hn, ← sum_mul, mul_comm _ (2:ℤ)] at v
  exact v

lemma var_lower (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (f : ℕ → ℤ)
    (hf : ∀ t, f t ^ 2 = 1) (hs : Small n k f) :
    ((k:ℤ)-2)*amount n k - 2*(k:ℤ)^3*(diagonal n-diagonal (n-k)) ≤
      (k:ℤ)*variation n k f := by
  have h : (k:ℤ)*(∑ x ∈ box n, coeff n k x * square f 0 k x) ≤
      2*(∑ x ∈ box n, coeff n k x * ((x.2:ℤ)+1)^2) +
      2*(k:ℤ)^3*(∑ x ∈ box n, coeff n k x) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hc : coeff n k x = 0
    · simp [hc]
    have hc' : 0 ≤ coeff n k x := coeff_nonneg n k 0 k (by omega) le_rfl x
    have h2 := block_bound n k hk f hf hs x (coeff_support n k x hc)
    linarith only [mul_le_mul_of_nonneg_left h2 hc']
  rw [diff_sq n k hk (by omega) f hf,count_sq n k hk (by omega),coeff_mass n k hk hn] at h
  linarith only [h]

end Erdos176
