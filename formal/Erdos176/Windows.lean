import Erdos176.Bound
/-! An edge between two consecutive windows costs a deficit when the endpoints disagree. -/
namespace Erdos176
open Finset

def Small (n k : ℕ) (f : ℕ → ℤ) :=
  ∀ a d : ℕ, 0 < a → 0 < d → a+(k-1)*d < n → ap k f a d ^ 2 ≤ (k:ℤ)

def deficit (k : ℕ) (f : ℕ → ℤ) (x : ℕ × ℕ) : ℤ :=
  if x.2 = 0 then 0 else max 0 ((k:ℤ) - ap k f x.1 x.2 ^ 2)

def edge (k : ℕ) (f : ℕ → ℤ) (x : ℕ × ℕ) : ℤ :=
  (f x.1 - f (x.1 + k*x.2))^2

def variation (n k : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ x ∈ box n, wt n k x * edge k f x

lemma deficit_nonneg (k : ℕ) (f : ℕ → ℤ) (x : ℕ × ℕ) : 0 ≤ deficit k f x := by
  unfold deficit
  split
  · exact le_rfl
  · exact le_max_left _ _

lemma deficit_sum (n q : ℕ) (hn : 0 < n) (hq : 1 ≤ q) (f : ℕ → ℤ)
    (hf : ∀ t, f t ^ 2 = 1) (hs : Small n (q+1) f) :
    2*(∑ x ∈ box n, wt n q x * deficit (q+1) f x) ≤ ((q:ℤ)+1)*q*diagonal n := by
  have h : 0 ≤ ∑ i ∈ range (q+1), ∑ j ∈ range (q+1),
      ∑ x ∈ box n, wt n q x * cross f i j x :=
    sum_nonneg fun i hi => sum_nonneg fun j hj =>
      cross_nonneg n q hq f i j (mem_range_succ_iff.mp hi) (mem_range_succ_iff.mp hj)
  have e : ∀ i, ∑ j ∈ range (q+1), ∑ x ∈ box n, wt n q x * cross f i j x =
      ∑ x ∈ box n, wt n q x * ∑ j ∈ range (q+1), cross f i j x := by
    intro i
    simp only [mul_sum]
    exact sum_comm
  simp_rw [e] at h
  rw [sum_comm] at h
  simp only [← mul_sum, cross_sum q f hf] at h
  rw [← zero_mass n q hn, mul_sum, mul_sum, ← sub_nonneg, ← sum_sub_distrib]
  apply h.trans
  apply sum_le_sum
  intro x _
  by_cases hw : wt n q x = 0
  · simp [hw]
  obtain ⟨ha,hx⟩ := wt_support hw
  by_cases hd : x.2 = 0
  · simp only [deficit, if_pos hd]
    exact le_of_eq (by ring)
  · have hh := hs x.1 x.2 ha (by omega) (by simpa using hx)
    simp only [Nat.cast_add,Nat.cast_one] at hh
    simp only [deficit,if_neg hd, max_eq_right (sub_nonneg.mpr hh),Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

lemma slide (f : ℕ → ℤ) (k a d : ℕ) :
    ap k f (a+d) d + f a = ap k f a d + f (a+k*d) := by
  have h : ap (k+1) f a d = ap k f (a+d) d + f a := by
    simp only [ap,sum_range_succ' _ k,zero_mul,add_zero]
    congr 1
    apply sum_congr rfl
    intro i _
    congr 1
    ring
  rw [← h]
  exact sum_range_succ _ k

lemma swap_cost (k t x y : ℤ) (hx : x^2 ≤ k) (hy : y^2 ≤ k)
    (ht : k < (t+1)^2) (ht0 : 0 ≤ t) (hd : y=x+2) :
    (k-1)*4 ≤ (t+1)*((k-x^2)+(k-y^2)) := by
  have hp : x+2 ≤ t := by
    by_contra h
    have hh : t+1 ≤ y := by omega
    nlinarith
  have hm : -t ≤ x := by
    by_contra h
    have hh : t+1 ≤ -x := by omega
    nlinarith
  have h1 : 0 ≤ t-1 := by omega
  by_cases hs : 0 ≤ x+1
  · have a := mul_nonneg h1 (sub_nonneg.mpr hy)
    have b := mul_nonneg hs (show 0 ≤ t-1-(x+1) by omega)
    subst y
    nlinarith only [a,b]
  · have a := mul_nonneg h1 (sub_nonneg.mpr hx)
    have b := mul_nonneg (show 0 ≤ -(x+1) by omega) (show 0 ≤ t-1+(x+1) by omega)
    rw [hd]
    nlinarith only [a,b]

lemma cost (n k t : ℕ) (hk : 1 ≤ k) (ht : k < (t+1)^2)
    (f : ℕ → ℤ) (hf : ∀ u, f u ^ 2 = 1) (hs : Small n k f)
    (a d : ℕ) (ha : 0 < a) (hend : a+k*d<n) :
    ((k:ℤ)-1)*edge k f (a,d) ≤ ((t:ℤ)+1)*(deficit k f (a,d)+deficit k f (a+d,d)) := by
  by_cases hd : d=0
  · simp [edge,deficit,hd]
  have hstep : k*d = (k-1)*d+d := by
    have he := Nat.sub_add_cancel hk
    simpa only [Nat.add_mul,one_mul] using congrArg (· * d) he.symm
  have hx := hs a d ha (by omega) (by omega)
  have hy := hs (a+d) d (by omega) (by omega) (by omega)
  have ht' : (k:ℤ) < ((t:ℤ)+1)^2 := by exact_mod_cast ht
  have h1 := slide f k a d
  have sg (u : ℕ) : f u = 1 ∨ f u = -1 := by
    have h := hf u
    have : (f u-1)*(f u+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h2|h2 <;> omega
  simp only [deficit,edge,if_neg hd, max_eq_right (sub_nonneg.mpr hx),
    max_eq_right (sub_nonneg.mpr hy)]
  rcases sg a with h2|h2 <;> rcases sg (a+k*d) with h3|h3
  · rw [h2,h3]
    nlinarith [mul_nonneg (show 0 ≤ (t:ℤ)+1 by omega)
      (add_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]
  · rw [h2,h3,show ((1:ℤ)- -1)^2=4 by decide]
    rw [add_comm ((k:ℤ)-_)]
    exact swap_cost _ _ _ _ hy hx ht' (by omega) (by omega)
  · rw [h2,h3,show ((-1:ℤ)-1)^2=4 by decide]
    exact swap_cost _ _ _ _ hx hy ht' (by omega) (by omega)
  · rw [h2,h3]
    nlinarith [mul_nonneg (show 0 ≤ (t:ℤ)+1 by omega)
      (add_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]

end Erdos176
