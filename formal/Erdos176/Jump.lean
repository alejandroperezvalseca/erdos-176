import Erdos176.GeneralPairs

/-! Squared changes of a window, bounded below using pairs of positions. -/
namespace Erdos176.Many
open Finset

def jump (k : ℕ) (f : ℕ → ℤ) (h : ℕ) (x : ℕ × ℕ) :=
  ap k f (x.1+h*x.2) x.2 - ap k f x.1 x.2

def energy (n q k : ℕ) (f : ℕ → ℤ) (h : ℕ) :=
  ∑ x ∈ box n, wt n q x * jump k f h x ^ 2

lemma ends (k : ℕ) (f : ℕ → ℤ) (h : ℕ) (x : ℕ × ℕ) :
    jump k f h x = ap h f (x.1+k*x.2) x.2 - ap h f x.1 x.2 := by
  have he := split_ap h k x.1 x.2 f
  rw [Nat.add_comm h k, split_ap] at he
  unfold jump
  omega

lemma jump_size (k : ℕ) (f : ℕ → ℤ) (hf : ∀ i, f i ^ 2 = 1) (h : ℕ) (x : ℕ × ℕ) :
    |jump k f h x| ≤ 2*(h:ℤ) := by
  rw [ends,abs_le]
  have h1 := trivial_bound h (x.1+k*x.2) x.2 f hf
  have h2 := trivial_bound h x.1 x.2 f hf
  omega

def diffAt (k : ℕ) (f : ℕ → ℤ) (x : ℕ × ℕ) (i : ℕ) :=
  f (x.1+(k+i)*x.2) - f (x.1+i*x.2)

lemma expand_jump (k : ℕ) (f : ℕ → ℤ) (h : ℕ) (x : ℕ × ℕ) :
    jump k f h x = ∑ i ∈ range h, diffAt k f x i := by
  rw [ends]
  simp only [ap,diffAt,sum_sub_distrib,Nat.add_mul,Nat.add_assoc]

lemma expand_pair (k : ℕ) (f : ℕ → ℤ) (x : ℕ × ℕ) (i j : ℕ) :
    prodPair f i j x + prodPair f (k+i) (k+j) x -
    prodPair f i (k+j) x - prodPair f (k+i) j x =
    2*diffAt k f x i * diffAt k f x j := by
  by_cases hd : x.2 = 0
  · simp [prodPair,diffAt,hd]
  simp only [prodPair,diffAt,if_neg hd]
  ring

lemma expand_energy (n q k : ℕ) (f : ℕ → ℤ) (h : ℕ) :
    (∑ i ∈ range h, ∑ j ∈ range h, (gram n q f i j + gram n q f (k+i) (k+j) -
      gram n q f i (k+j) - gram n q f (k+i) j)) = 2*energy n q k f h := by
  simp only [gram,← sum_add_distrib,← sum_sub_distrib,← mul_add,← mul_sub,expand_pair]
  have hi (i : ℕ) :
      ∑ j ∈ range h, ∑ x ∈ box n, wt n q x * (2*diffAt k f x i * diffAt k f x j) =
      ∑ x ∈ box n, ∑ j ∈ range h, wt n q x * (2*diffAt k f x i * diffAt k f x j) :=
    sum_comm
  simp_rw [hi]
  rw [sum_comm,energy,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [expand_jump]
  simp only [← mul_sum, ← sum_mul]
  ring

lemma entry_lower (n q k h : ℕ) (hq : 1 ≤ q) (hn : q ≤ n) (hk : 0 < k)
    (hh : h ≤ k) (hqh : k+h ≤ q)
    (f : ℕ → ℤ) (hf : ∀ i, f i ^ 2 = 1) (hs : Small n k f)
    (i j : ℕ) (hi : i < h) (hj : j < h) :
    (if i=j then 2*(k:ℤ)*amount n q else 0) - 2*cap n q k ≤
      (k:ℤ)*(gram n q f i j + gram n q f (k+i) (k+j) -
        gram n q f i (k+j) - gram n q f (k+i) j) := by
  have h1 := gram_cap n q k hq hn hk f hf hs i (k+j) (by omega) (by omega)
  have h2 := gram_cap n q k hq hn hk f hf hs j (k+i) (by omega) (by omega)
  rw [gram_symm n q f (k+i) j]
  split
  next he =>
    subst j
    rw [gram_diag n q (by omega) f hf,gram_diag n q (by omega) f hf]
    linarith only [h1,h2]
  next =>
    have h3 := gram_nonneg n q hq f i j (by omega) (by omega)
    have h4 := gram_nonneg n q hq f (k+i) (k+j) (by omega) (by omega)
    linarith only [h1,h2,mul_nonneg (Int.natCast_nonneg k) (add_nonneg h3 h4)]

lemma energy_lower (n q k h : ℕ) (hq : 1 ≤ q) (hn : q ≤ n) (hk : 0 < k)
    (hh : h ≤ k) (hqh : k+h ≤ q) (hc : 2*(h:ℤ)*cap n q k ≤ k*amount n q)
    (f : ℕ → ℤ) (hf : ∀ i, f i ^ 2 = 1) (hs : Small n k f) :
    (h:ℤ)*amount n q ≤ 2*energy n q k f h := by
  have hb : (∑ i ∈ range h, ∑ j ∈ range h,
      ((if i=j then 2*(k:ℤ)*amount n q else 0) - 2*cap n q k)) ≤
      (k:ℤ)*(2*energy n q k f h) := by
    rw [← expand_energy,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_sum]
    exact sum_le_sum fun j hj => entry_lower n q k h hq hn hk hh hqh f hf hs
      i j (mem_range.mp hi) (mem_range.mp hj)
  have he : ∀ i ∈ range h, (∑ j ∈ range h,
      ((if i=j then 2*(k:ℤ)*amount n q else 0) - 2*cap n q k)) =
      2*(k:ℤ)*amount n q - (h:ℤ)*(2*cap n q k) := by
    intro i hi
    simp [sum_sub_distrib,hi]
  rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul] at hb
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<k by omega)
  linarith only [hb,mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg h)]

end Erdos176.Many
