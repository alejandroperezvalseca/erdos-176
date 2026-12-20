import Erdos176.Four.Base

/-! A residue class of L signs with sum T contributes L²-T²
to four times the number of opposite pairs. -/
namespace Erdos176.Four
open Finset
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def cell (n : ℕ) (f : ℕ → ℤ) (e : ℤ) (s p a : ℕ) :=
  ∑ t ∈ range p, pair n f e s (t+1) a

def column (n : ℕ) (f : ℕ → ℤ) (e : ℤ) (s p r : ℕ) :=
  ∑ i ∈ range n, cell n f e s p (r+i*s)

lemma cell_zero (n : ℕ) (f : ℕ → ℤ) (e : ℤ) (s p a : ℕ) (ha : n ≤ a) :
    cell n f e s p a = 0 := by
  apply sum_eq_zero
  intro t _
  exact if_neg (by omega)

lemma partition (n : ℕ) (f : ℕ → ℤ) (e : ℤ) (s p : ℕ) (hs : 0 < s) :
    tally n f e s p = ∑ r ∈ range s, column n f e s p r := by
  unfold tally row column
  rw [sum_comm]
  change (∑ a ∈ range n, cell n f e s p a) = _
  rw [← sum_product (s:=range s) (t:=range n)
    (f:=fun x : ℕ × ℕ => cell n f e s p (x.1+x.2*s))]
  symm
  have pos (a : ℕ) (h : cell n f e s p a ≠ 0) : a < n := by
    exact lt_of_not_ge (fun hh => h (cell_zero _ _ _ _ _ _ hh))
  refine sum_bij_ne_zero (fun x _ _ => x.1+x.2*s) ?_ ?_ ?_ ?_
  · intro x _ h
    exact mem_range.mpr (pos _ h)
  · rintro ⟨r,i⟩ hr _ ⟨t,j⟩ ht _ he
    simp only [mem_product,mem_range] at hr ht
    change r+i*s=t+j*s at he
    have eq := congrArg (fun z => z%s) he
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr.1, Nat.mod_eq_of_lt ht.1] at eq
    subst t
    have := Nat.eq_of_mul_eq_mul_right hs (Nat.add_left_cancel he)
    exact Prod.ext rfl this
  · intro a ha hv
    have h1 := mem_range.mp ha
    have hh : a%s+a/s*s=a := by rw [Nat.mul_comm,Nat.mod_add_div]
    refine ⟨(a%s,a/s),mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hs),
      mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self _ _) h1)⟩,?_,hh⟩
    simpa only [hh] using hv
  · intro _ _ _
    rfl

def half (g : ℕ → ℤ) (e : ℤ) (i j : ℕ) := if i<j then 1+e*g i*g j else 0

lemma both (g : ℕ → ℤ) (hg : ∀ i, g i ^ 2 = 1) (e : ℤ) (l : ℕ) :
    2*(∑ i ∈ range l, ∑ j ∈ range l, half g e i j) =
    (l:ℤ)^2-l+e*((∑ i ∈ range l, g i)^2-l) := by
  have he (i j : ℕ) : half g e i j + half g e j i =
      1+e*g i*g j - (if i=j then 1+e else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [half,h,not_lt.mpr h.le,h.ne]
    · subst j
      simp only [half,lt_self_iff_false,if_false,if_true]
      linarith only [congrArg (fun z => e*z) (hg i)]
    · simp [half,h,not_lt.mpr h.le,Ne.symm h.ne]
      ring
  have hev (i) (hi : i ∈ range l) : (∑ j ∈ range l, (if i=j then 1+e else 0))=1+e := by
    simp [hi]
  rw [two_mul]
  conv => lhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib,he]
  have hel := sum_congr (s₁:=range l) rfl hev
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,hel,
    sum_const, card_range,nsmul_eq_mul]
  ring

lemma cell_expand (n : ℕ) (f : ℕ → ℤ) (e : ℤ) (s p r l : ℕ)
    (hlen : ∀ i, r+i*s<n ↔ i<l) (hl : l ≤ p+1) (i : ℕ) :
    cell n f e s p (r+i*s) =
    ∑ j ∈ range l, half (fun u => f (r+u*s)) e i j := by
  have eq (t : ℕ) : r+i*s+s*(t+1)=r+(i+t+1)*s := by ring
  have good (t : ℕ) (ht : pair n f e s (t+1) (r+i*s) ≠ 0) : i+t+1 < l := by
    apply (hlen _).mp
    rw [← eq]
    by_contra hb
    exact ht (if_neg hb)
  refine sum_bij_ne_zero (fun t _ _ => i+t+1) ?_ ?_ ?_ ?_
  · intro t _ ht
    exact mem_range.mpr (good t ht)
  · intro a _ _ b _ _ h
    exact Nat.add_left_cancel (Nat.add_right_cancel h)
  · intro j hj hv
    rw [mem_range] at hj
    have hij : i<j := by
      by_contra he
      simp [half,he] at hv
    have h : i+(j-i-1)+1=j := by omega
    refine ⟨j-i-1,mem_range.mpr (by omega),?_,h⟩
    rw [pair,eq,h,if_pos ((hlen j).mpr hj)]
    simpa only [half, if_pos hij] using hv
  · intro t _ ht
    have hj := good t ht
    change pair _ _ _ _ _ _ = half _ _ i (i+t+1)
    rw [pair,eq,if_pos ((hlen _).mpr hj),half,if_pos (by omega)]

lemma column_count (hf : Period.Signs f) (n s p r l : ℕ) (e : ℤ)
    (hlen : ∀ i, r+i*s<n ↔ i<l) (hl : l ≤ p+1) (hn : l ≤ n) :
    2*column n f e s p r = (l:ℤ)^2-l+e*(ap l f r s ^ 2-l) := by
  have he : column n f e s p r = ∑ i ∈ range l, cell n f e s p (r+i*s) := by
    symm
    apply sum_subset (range_mono hn)
    intro i _ hi
    apply cell_zero
    exact le_of_not_gt (fun h => hi (mem_range.mpr ((hlen i).mp h)))
  rw [he]
  simp_rw [cell_expand n f e s p r l hlen hl]
  apply both (fun i => f (r+i*s))
  intro i
  rcases hf (r+i*s) with h|h <;> simp [h]

end Erdos176.Four
