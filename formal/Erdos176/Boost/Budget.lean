import Erdos176.GeneralPairs

/-! The budget of all interval squares in a putative avoiding signing. -/
namespace Erdos176.Boost
open Finset

lemma sum_diag (n q : ℕ) :
    total n q = ∑ d ∈ range n, diagonal (n-q*d) := by
  simp only [total,box,sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  have h := single_mass n q d
  dsimp only at h
  linarith only [h,diag_mass (n-q*d)]

lemma total_step (n q : ℕ) (hq : 1 ≤ q) :
    total (n+q) q = diagonal (n+q)+total n q := by
  rw [sum_diag,sum_diag]
  have h : ∑ d ∈ range (n+q), diagonal (n+q-q*d) =
      ∑ d ∈ range (n+1), diagonal (n+q-q*d) := by
    symm
    apply sum_subset (range_mono (by omega))
    intro d _ hd
    rw [mem_range] at hd
    have h1 := Nat.mul_le_mul_left q (show n+1 ≤ d by omega)
    rw [Nat.mul_succ] at h1
    have h2 := Nat.le_mul_of_pos_left n hq
    simp [show n+q-q*d=0 by omega,diagonal]
  rw [h,sum_range_succ']
  simp [Nat.mul_succ,add_comm]
  apply sum_congr rfl
  intro x _
  congr 1
  omega

lemma mass_trap (n q : ℕ) (hq : 1 ≤ q) :
    ((n:ℤ)-1-2*q)*diagonal n ≤ 4*q*(total n q-diagonal n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < q
    · have h1 := diag_nonneg n
      have h2 : diagonal n ≤ total n q := by
        rw [sum_diag]
        by_cases h : n=0
        · simp [h,diagonal]
        simpa using single_le_sum (f:=fun d => diagonal (n-q*d))
          (fun _ _ => diag_nonneg _) (show 0 ∈ range n by simp [Nat.pos_of_ne_zero h])
      linarith only [mul_nonneg (show (0:ℤ) ≤ 2*q+1-n by omega) h1,
        mul_nonneg (Int.natCast_nonneg q) (sub_nonneg.mpr h2)]
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    rw [Nat.add_comm] at hm
    subst n
    have he := ih m (by omega)
    rw [total_step m q hq,Nat.cast_add]
    have hu : 0 ≤ (q:ℤ)^2-1 := by
      have : (1:ℤ) ≤ q := by omega
      nlinarith
    have hv : 0 ≤ (q:ℤ)*(3*m^2+2*m*((q:ℤ)^2-1)+3*m*q+((q:ℤ)+1)*((q:ℤ)^2-1)) := by
      positivity
    have h1 := diag_mass (m+q)
    rw [Nat.cast_add] at h1
    have h2 := diag_mass m
    linarith only [he,hv,congrArg (fun z : ℤ => ((m:ℤ)+q-1-2*q)*z) h1,
      congrArg (fun z : ℤ => ((m:ℤ)-1+2*q)*z) h2]

def term (n q : ℕ) (f : ℕ → ℤ) (d : ℕ) (p : (ℕ × ℕ) × ℕ) :=
  if p.1.1 < p.1.2 then Many.weights n q p.1.1 p.1.2 (p.2,d) *
    square f p.1.1 p.1.2 (p.2,d) else 0

def sectionMass (n q : ℕ) (f : ℕ → ℤ) (d : ℕ) :=
  ∑ p ∈ box (q+1) ×ˢ range n, term n q f d p

def budget (n q : ℕ) (f : ℕ → ℤ) := ∑ d ∈ range n, sectionMass n q f d

lemma term_nonneg (n q : ℕ) (f : ℕ → ℤ) (d : ℕ) (p : (ℕ × ℕ) × ℕ)
    (hp : p ∈ box (q+1) ×ˢ range n) : 0 ≤ term n q f d p := by
  simp only [box,mem_product,mem_range] at hp
  unfold term
  split
  · exact mul_nonneg (coeff_nonneg _ _ _ _ (by omega) (by omega) _) (sq_nonneg _)
  · exact le_rfl

lemma section_nonneg (n q : ℕ) (f : ℕ → ℤ) (d : ℕ) : 0 ≤ sectionMass n q f d :=
  sum_nonneg fun p hp => term_nonneg n q f d p hp

lemma budget_nonneg (n q : ℕ) (f : ℕ → ℤ) : 0 ≤ budget n q f :=
  sum_nonneg fun d _ => section_nonneg n q f d

def upperPair (n q : ℕ) (f : ℕ → ℤ) (i j : ℕ) :=
  if i<j then Many.gram n q f i j else 0

lemma budget_eq (n q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℤ) :
    budget n q f = ∑ i ∈ range (q+1), ∑ j ∈ range (q+1), upperPair n q f i j := by
  unfold budget sectionMass
  simp only [sum_product]
  rw [sum_comm]
  unfold box
  rw [sum_product]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hi hj
  by_cases hij : i<j
  · have h := Many.telescoping n q i j (by omega) (by omega) hq (square f i j)
    simp_rw [expand f i j hij.le] at h
    simp only [term,upperPair,if_pos hij,Many.gram]
    rw [← h,box,sum_product,sum_comm]
  · simp [term,upperPair,hij]

lemma budget_cross (n q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℤ) :
    2*budget n q f =
      ∑ i ∈ range (q+1), ∑ j ∈ range (q+1), ∑ x ∈ box n, wt n q x * cross f i j x := by
  have he (i j : ℕ) : ∑ x ∈ box n, wt n q x * cross f i j x =
      upperPair n q f i j + upperPair n q f j i := by
    rcases lt_trichotomy i j with hij|hij|hij
    · simp [cross,upperPair,Many.gram,hij,hij.ne,not_lt_of_ge hij.le]
    · subst j; simp [cross,upperPair]
    · simp only [cross,upperPair,if_neg hij.ne',if_neg (not_lt_of_ge hij.le),if_pos hij,zero_add]
      exact Many.gram_symm n q f i j
  simp_rw [he,sum_add_distrib]
  rw [budget_eq n q hq,two_mul]
  congr 1
  exact sum_comm

lemma budget_upper (n q : ℕ) (hn : 0 < n) (hq : 1 ≤ q) (f : ℕ → ℤ)
    (hf : ∀ t, f t ^ 2 = 1)
    (hs : ∀ a d : ℕ, 0 < a → 0 < d → a+q*d<n → ap (q+1) f a d ^ 2 ≤ 1) :
    4*budget n q f ≤ (2*(q:ℤ)^2+4*q+1-n)*diagonal n := by
  have h := budget_cross n q hq f
  have he (i : ℕ) : ∑ j ∈ range (q+1), ∑ x ∈ box n, wt n q x * cross f i j x =
      ∑ x ∈ box n, wt n q x * ∑ j ∈ range (q+1), cross f i j x := by
    simp only [mul_sum]
    exact sum_comm
  simp_rw [he] at h
  rw [sum_comm] at h
  simp only [← mul_sum, cross_sum q f hf] at h
  have hh : 2*budget n q f ≤ ((q:ℤ)+1)*q*diagonal n-2*q*(total n q-diagonal n) := by
    rw [h,← zero_mass n q hn,total]
    simp only [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    by_cases hw : wt n q x = 0
    · simp [hw]
    obtain ⟨ha,hx⟩ := wt_support hw
    by_cases hd : x.2 = 0
    · simp only [if_pos hd]; exact le_of_eq (by ring)
    have h1 := mul_le_mul_of_nonneg_left (hs x.1 x.2 ha (by omega) hx) (wt_nonneg n q x)
    simp only [if_neg hd,mul_zero]
    linarith only [h1]
  linarith only [hh,mass_trap n q hq]

end Erdos176.Boost
