import Erdos176.Intervals
namespace Erdos176
open Finset
namespace Many

def weights (n k i j : ℕ) (x : ℕ × ℕ) : ℤ :=
  wt n k x - extWt n k 1 i x - extWt n k 1 j x + extWt n k 2 (i+j) x

lemma telescoping (n k i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) (hk : 1 ≤ k) (F : ℕ × ℕ → ℤ) :
    ∑ x ∈ box n, weights n k i j x * F x =
    ∑ x ∈ box n, wt n k x * diff F i j x := by
  simp only [weights,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
  rw [shift n k 1 i hk (by omega), shift n k 1 j hk (by omega),
    shift n k 2 (i+j) hk (by omega)]
  simp only [diff,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]

lemma weight_support (n k i j : ℕ) (x : ℕ × ℕ) (h : weights n k i j x ≠ 0) : wt n k x ≠ 0 := by
  intro he
  have he' (c b : ℕ) : extWt n k c b x = 0 := by
    by_contra hn
    obtain ⟨hl,hr⟩ := ext_support hn
    unfold wt at he
    have h1 : (0:ℤ) < x.1 := by omega
    have h2 : (0:ℤ) < ((n-(x.1+k*x.2) : ℕ):ℤ) := by omega
    exact (mul_pos h1 h2).ne' he
  simp [weights,he,he'] at h

lemma weight_mass (n k i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) (hk : 1 ≤ k) (hn : k ≤ n) :
    ∑ x ∈ box n, weights n k i j x = diagonal n - diagonal (n-k) := by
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
  have e : ∀ x : ℕ × ℕ, diff (fun _ => 1) i j x =
      (if x.2=0 then (1:ℤ) else 0) - (if x.2=1 then (1:ℤ) else 0) := by
    intro x
    simp only [diff]
    split_ifs <;> omega
  have v := telescoping n k i j hi hj hk (fun _ => 1)
  simp only [e,mul_sub,sum_sub_distrib,mul_one] at v
  rwa [zero_mass n k h,hz] at v

lemma all_count_sq (n k i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) (hk : 1 ≤ k) (hn : 0 < n) :
    ∑ x ∈ box n, weights n k i j x * ((x.2:ℤ)+1)^2 = amount n k := by
  have he : ∀ x : ℕ × ℕ, diff (fun x => ((x.2:ℤ)+1)^2) i j x =
      2 - (if x.2=0 then (1:ℤ) else 0) := by
    intro x
    obtain ⟨a,_|_|d⟩ := x
    · simp [diff]
    · norm_num [diff]
    · simp only [diff, Nat.succ_ne_zero, if_false, if_pos (show 1 ≤ d+2 by omega),
        if_pos (show 2 ≤ d+2 by omega), Nat.add_sub_cancel,
        show d+1+1-2=d by omega, Nat.cast_add,Nat.cast_one]
      ring
  have v := telescoping n k i j hi hj hk (fun x => ((x.2:ℤ)+1)^2)
  simp only [he,mul_sub,sum_sub_distrib] at v
  rw [zero_mass n k hn, ← sum_mul, mul_comm _ (2:ℤ)] at v
  exact v

lemma many_blocks (n k d : ℕ) (hd : 0 < d) (hk : 0 < k) (f : ℕ → ℤ) (hf : ∀ t, f t ^ 2 = 1)
    (hs : Small n k f) (m a : ℕ) (ha : 0 < a) (he : a + m*d < n+d) :
    ∃ u v : ℤ, ap m f a d = u+v ∧ (k:ℤ)*u^2 ≤ (m:ℤ)^2 ∧ v^2 ≤ (k:ℤ)^2 := by
  induction m using Nat.strong_induction_on generalizing a with
  | h m ih =>
    by_cases h : m < k
    · refine ⟨0,ap m f a d, by simp, by simp, ?_⟩
      have h' := trivial_bound m a d f hf
      have hm : -(k:ℤ) ≤ ap m f a d ∧ ap m f a d ≤ (k:ℤ) := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hm.1) (sub_nonneg.mpr hm.2)]
    · let b := m-k
      have hb : k+b = m := by unfold b; omega
      have hm : a+k*d+b*d < n+d := by
        rw [add_assoc, ← Nat.add_mul, hb]
        exact he
      obtain ⟨u,v,hv,hu,hw⟩ := ih b (by unfold b; omega) (a+k*d) (by omega) hm
      have h1 : (k-1)*d+d = k*d := by
        simpa only [Nat.add_mul,one_mul] using congrArg (· * d) (Nat.sub_add_cancel (show 1 ≤ k from hk))
      have h2 := hs a d ha hd (by omega)
      refine ⟨ap k f a d + u, v, ?_, ?_, hw⟩
      · rw [← hb,split_ap,hv,add_assoc]
      · rw [← hb,Nat.cast_add]
        exact join_squares _ _ _ _ (by omega) (by omega) hu h2

lemma interval_bound (n q k i j : ℕ) (hk : 0 < k) (hij : i < j) (hj : j ≤ q)
    (f : ℕ → ℤ) (hf : ∀ t, f t ^ 2 = 1) (hs : Small n k f)
    (x : ℕ × ℕ) (hx : wt n q x ≠ 0) :
    (k:ℤ)*square f i j x ≤ 2*((x.2:ℤ)+1)^2 + 2*(k:ℤ)^3 := by
  obtain ⟨ha,he⟩ := wt_support hx
  have he' : x.1+i*x.2+(x.2+1)*(j-i)< n+(j-i) := by
    have h := Nat.mul_le_mul_right x.2 hj
    have h' := Nat.mul_le_mul_right x.2 hij.le
    rw [Nat.succ_mul, Nat.mul_comm x.2 (j-i), Nat.sub_mul]
    omega
  obtain ⟨u,v,hv,hu,hw⟩ := many_blocks n k (j-i) (by omega) hk f hf hs (x.2+1)
    (x.1+i*x.2) (by omega) he'
  have eq : path f i j x = ap (x.2+1) f (x.1+i*x.2) (j-i) := rfl
  rw [square,eq,hv]
  simp only [Nat.cast_add,Nat.cast_one] at hu
  nlinarith only [hu, mul_le_mul_of_nonneg_left hw (Int.natCast_nonneg k),
    mul_nonneg (Int.natCast_nonneg k) (sq_nonneg (u-v))]

def gram (n q : ℕ) (f : ℕ → ℤ) (i j : ℕ) : ℤ :=
  ∑ x ∈ box n, wt n q x * prodPair f i j x

lemma gram_symm (n q : ℕ) (f : ℕ → ℤ) (i j : ℕ) :
    gram n q f i j = gram n q f j i := by
  apply sum_congr rfl
  intro x _
  unfold prodPair
  split <;> ring

lemma gram_diag (n q : ℕ) (hn : 0 < n) (f : ℕ → ℤ) (hf : ∀ t, f t ^ 2 = 1) (i : ℕ) :
    gram n q f i i = amount n q := by
  have he : ∀ x : ℕ × ℕ, prodPair f i i x = 2 - (if x.2=0 then (1:ℤ) else 0) := by
    intro x
    unfold prodPair
    split
    · rw [hf]; decide
    · rw [mul_assoc, ← sq, hf]; decide
  unfold gram amount
  simp only [he,mul_sub,sum_sub_distrib]
  rw [zero_mass n q hn, ← sum_mul, mul_comm _ (2:ℤ)]
  rfl

lemma gram_nonneg (n q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℤ) (i j : ℕ) (hi : i ≤ q) (hj : j ≤ q) :
    0 ≤ gram n q f i j := by
  rcases le_total i j with hij|hji
  · exact pair_nonneg n q hq f i j hi hj hij
  rw [gram_symm]
  exact pair_nonneg n q hq f j i hj hi hji

def cap (n q k : ℕ) : ℤ := 2*amount n q + 2*(k:ℤ)^3*(diagonal n - diagonal (n-q))

lemma gram_cap (n q k : ℕ) (hq : 1 ≤ q) (hn : q ≤ n) (hk : 0 < k) (f : ℕ → ℤ)
    (hf : ∀ t, f t ^ 2 = 1) (hs : Small n k f) (i j : ℕ) (hij : i < j) (hj : j ≤ q) :
    (k:ℤ) * gram n q f i j ≤ cap n q k := by
  have hi := hij.le.trans hj
  have h : (k:ℤ)*(∑ x ∈ box n, weights n q i j x * square f i j x) ≤
      2*(∑ x ∈ box n, weights n q i j x * ((x.2:ℤ)+1)^2) +
      2*(k:ℤ)^3*(∑ x ∈ box n, weights n q i j x) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hc : weights n q i j x = 0
    · simp [hc]
    have hc' : 0 ≤ weights n q i j x := coeff_nonneg n q i j hi hj x
    have h2 := interval_bound n q k i j hk hij hj f hf hs x (weight_support n q i j x hc)
    linarith only [mul_le_mul_of_nonneg_left h2 hc']
  rw [telescoping n q i j hi hj hq,all_count_sq n q i j hi hj hq (by omega),
    weight_mass n q i j hi hj hq hn] at h
  simp_rw [expand f i j hij.le] at h
  exact h

end Many
end Erdos176
