import Erdos176.Moment
import Mathlib.Tactic.Positivity

/-! Integer weights and reindexing an interval after extending it in either direction. -/
namespace Erdos176.Quartic
open Finset

def weight (n q : ℕ) (x : ℕ × ℕ) : ℤ :=
  wt n q x * ((n:ℤ)^2 + n*q*x.2 + wt n q x)

def diag (n : ℕ) : ℤ := ∑ a ∈ range n, weight n 0 (a,0)
def mass (n q : ℕ) : ℤ := ∑ x ∈ box n, weight n q x

lemma weight_nonneg (n q : ℕ) (x : ℕ × ℕ) : 0 ≤ weight n q x := by
  have hw := wt_nonneg n q x
  unfold weight
  positivity

lemma diag_nonneg (n : ℕ) : 0 ≤ diag n :=
  sum_nonneg fun _ _ => weight_nonneg _ _ _

lemma support {n q : ℕ} {x : ℕ × ℕ} (h : weight n q x ≠ 0) :
    0 < x.1 ∧ x.1+q*x.2 < n := wt_support (left_ne_zero_of_mul h)

lemma zero_step (n q : ℕ) (hn : 0 < n) :
    (∑ x ∈ box n, weight n q x * (if x.2 = 0 then (1:ℤ) else 0)) = diag n := by
  simp [box, sum_product, diag, weight, wt, hn]

def moved (n q i c z : ℕ) (x : ℕ × ℕ) :=
  weight n q (x.1-(i*(x.2+c)+z),x.2+c)

/-- For an interval starting at x.1 with x.2 steps, the new interval starts z
positions earlier and has c additional steps. Its left endpoint is in slot i. -/
lemma move_sum (n q i r c z : ℕ) (hr : 1 ≤ r) (hi : i+r ≤ q) (hz : z ≤ r*c)
    (F : ℕ × ℕ → ℤ) :
    ∑ x ∈ box n, moved n q i c z x * F x =
    ∑ x ∈ box n, weight n q x * (if c ≤ x.2 then F (x.1+i*x.2+z,x.2-c) else 0) := by
  refine sum_bij_ne_zero (fun x _ _ => (x.1-(i*(x.2+c)+z),x.2+c)) ?_ ?_ ?_ ?_
  · rintro ⟨x,d⟩ _ hv
    have e := support (left_ne_zero_of_mul hv)
    simp only at e
    have h := Nat.le_mul_of_pos_left (d+c) (show 0 < q by omega)
    simp only [box, mem_product, mem_range]
    omega
  · rintro ⟨x,d⟩ _ hv ⟨y,e⟩ _ hw he
    have h1 := (support (left_ne_zero_of_mul hv)).1
    have h2 := (support (left_ne_zero_of_mul hw)).1
    simp only [Prod.mk.injEq] at he h1 h2 ⊢
    obtain rfl : d = e := by omega
    omega
  · rintro ⟨a,d⟩ _ hv
    have h := support (left_ne_zero_of_mul hv)
    simp only at h hv
    have hd : c ≤ d := by
      by_contra e
      simp [e] at hv
    have h1 := Nat.mul_le_mul_right d hi
    rw [add_mul] at h1
    have h2 := Nat.mul_le_mul_left r hd
    have h3 := Nat.le_mul_of_pos_left d (show 0 < q by omega)
    rw [if_pos hd] at hv
    have he : a+i*d+z-(i*(d-c+c)+z) = a := by rw [Nat.sub_add_cancel hd]; omega
    refine ⟨(a+i*d+z,d-c),?_,?_,?_⟩
    · simp only [box,mem_product,mem_range]
      omega
    · simpa only [moved,add_assoc,Nat.sub_add_cancel hd,Nat.add_sub_cancel] using hv
    · exact Prod.ext he (Nat.sub_add_cancel hd)
  · rintro ⟨x,d⟩ _ hv
    have hs := (support (left_ne_zero_of_mul hv)).1
    simp only at hs
    have he : x-(i*(d+c)+z)+i*(d+c)+z = x := by omega
    simp only [moved,if_pos (show c ≤ d+c by omega),Nat.add_sub_cancel,he]

end Erdos176.Quartic
