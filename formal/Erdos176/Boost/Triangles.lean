import Erdos176.GeneralPairs

/-! Adding a triangular weight in the step preserves the second moment inequality. -/
namespace Erdos176.Boost
open Finset

def tri (q c : ℕ) (x : ℕ × ℕ) : ℤ := ((q-(x.2+c) : ℕ):ℤ)

def tw (n d q : ℕ) (x : ℕ × ℕ) := wt n d x * tri q 0 x

def ew (n d q c h : ℕ) (x : ℕ × ℕ) := extWt n d c h x * tri q c x

lemma tri_coeff (n d q i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) (x : ℕ × ℕ) :
    0 ≤ tw n d q x - ew n d q 1 i x - ew n d q 1 j x + ew n d q 2 (i+j) x := by
  have e (u : ℕ) (hu : u ≤ i+j) (hd : i+j ≤ d+u) :
      extWt n d 2 (i+j) x ≤ extWt n d 1 u x := by
    unfold extWt
    simp only [Nat.mul_two,Nat.mul_one]
    exact mul_le_mul (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  apply products (coeff_nonneg n d i j hi hj x) _ (e i (by omega) (by omega))
    (e j (by omega) (by omega))
  all_goals first | (unfold tri; omega) | (unfold extWt; positivity)

lemma tri_shift (n d q c h : ℕ) (hd : 1 ≤ d) (hh : h ≤ d*c) (F : ℕ × ℕ → ℤ) :
    ∑ x ∈ box n, ew n d q c h x * F x =
    ∑ x ∈ box n, tw n d q x * (if c ≤ x.2 then F (x.1+h,x.2-c) else 0) := by
  simp only [ew,mul_assoc]
  rw [shift n d c h hd hh (fun x => tri q c x * F x)]
  apply sum_congr rfl
  intro x _
  by_cases hc : c ≤ x.2
  · simp [hc,tw,tri,Nat.sub_add_cancel hc,mul_assoc]
  simp [hc]

lemma tri_pair (n d q : ℕ) (hd : 1 ≤ d) (f : ℕ → ℤ) (i j : ℕ)
    (hi : i ≤ d) (hj : j ≤ d) (hij : i ≤ j) :
    0 ≤ ∑ x ∈ box n, tw n d q x * prodPair f i j x := by
  have h : 0 ≤ ∑ x ∈ box n, (tw n d q x - ew n d q 1 i x - ew n d q 1 j x +
      ew n d q 2 (i+j) x) * square f i j x :=
    sum_nonneg fun x _ => mul_nonneg (tri_coeff n d q i j hi hj x) (sq_nonneg _)
  simp only [add_mul,sub_mul,sum_add_distrib,sum_sub_distrib] at h
  rw [tri_shift n d q 1 i hd (by omega), tri_shift n d q 1 j hd (by omega),
    tri_shift n d q 2 (i+j) hd (by omega)] at h
  simp_rw [← expand f i j hij, diff,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  exact h

lemma tri_cross (n d q : ℕ) (hd : 1 ≤ d) (f : ℕ → ℤ) (i j : ℕ)
    (hi : i ≤ d) (hj : j ≤ d) :
    0 ≤ ∑ x ∈ box n, tw n d q x * cross f i j x := by
  by_cases he : i=j
  · simp [cross,he]
  simp only [cross, if_neg he]
  rcases le_total i j with hij|hji
  · exact tri_pair n d q hd f i j hi hj hij
  have h : ∀ x, prodPair f i j x = prodPair f j i x := by
    intro x
    unfold prodPair
    split <;> ring
  simp_rw [h]
  exact tri_pair n d q hd f j i hj hi hji

def active (n d q : ℕ) (x : ℕ × ℕ) := if x.2=0 then (0:ℤ) else tw n d q x

def mass (n d q : ℕ) := ∑ x ∈ box n, active n d q x

def short (n d q : ℕ) (f : ℕ → ℤ) :=
  ∑ x ∈ box n, active n d q x * ap (d+1) f x.1 x.2 ^ 2

lemma tri_moment (n d q : ℕ) (hn : 0 < n) (hd : 1 ≤ d) (f : ℕ → ℤ)
    (hf : ∀ u, f u ^ 2 = 1) :
    ((d:ℤ)+1)*(2*mass n d q - (d:ℤ)*q*diagonal n) ≤ 2*short n d q f := by
  have h : 0 ≤ ∑ i ∈ range (d+1), ∑ j ∈ range (d+1),
      ∑ x ∈ box n, tw n d q x * cross f i j x :=
    sum_nonneg fun i hi => sum_nonneg fun j hj =>
      tri_cross n d q hd f i j (mem_range_succ_iff.mp hi) (mem_range_succ_iff.mp hj)
  have e : ∀ i, ∑ j ∈ range (d+1), ∑ x ∈ box n, tw n d q x * cross f i j x =
      ∑ x ∈ box n, tw n d q x * ∑ j ∈ range (d+1), cross f i j x := by
    intro i
    simp only [mul_sum]
    exact sum_comm
  simp_rw [e] at h
  rw [sum_comm] at h
  simp only [← mul_sum, cross_sum d f hf] at h
  rw [mass,short,← zero_mass n d hn,← sub_nonneg]
  simp only [mul_sum,← sum_sub_distrib]
  apply h.trans
  apply sum_le_sum
  intro x _
  by_cases hr : x.2 = 0
  · simp [active,tw,tri,hr]; ring_nf; exact le_rfl
  · simp only [active,if_neg hr,mul_zero,sub_zero]
    exact le_of_eq (by ring)

end Erdos176.Boost
