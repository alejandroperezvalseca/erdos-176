import Erdos176.Kernel
import Mathlib.Data.Fintype.Basic

/-! Exact verification of sums of squares. Matrices and rank-one updates use integers.
No statement about floating-point search or about an eigensolver is needed. -/
namespace Erdos176.Cert
open Finset

abbrev Sparse (n : ℕ) := List (Fin n × ℤ)
abbrev Row (n : ℕ) := Vector ℤ n
abbrev Mat (n : ℕ) := Vector (Row n) n

variable {n : ℕ}

def lin (x : Fin n → ℤ) (v : Sparse n) : ℤ :=
  (v.map (fun p => p.2 * x p.1)).sum

def dot (x : Fin n → ℤ) (r : Row n) : ℤ :=
  ∑ i : Fin n, r[i.val]*x i

def quad (x : Fin n → ℤ) (M : Mat n) : ℤ :=
  ∑ i : Fin n, dot x M[i.val] * x i

def zeroMat (n : ℕ) : Mat n := Vector.replicate n (Vector.replicate n 0)

lemma quad_zero (x : Fin n → ℤ) : quad x (zeroMat n) = 0 := by
  simp [quad,zeroMat,dot]

def incr (r : Row n) (i : Fin n) (a : ℤ) : Row n := r.set i.val (r[i.val]+a)

lemma dot_incr (r : Row n) (i : Fin n) (a : ℤ) (x : Fin n → ℤ) :
    dot x (incr r i a) = dot x r + a*x i := by
  have he (j : Fin n) : (incr r i a)[j.val] * x j =
      r[j.val]*x j + if i=j then a*x i else 0 := by
    by_cases h : i=j
    · subst j
      simp [incr,add_mul]
    have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [incr,hn,h]
  simp only [dot, he, sum_add_distrib]
  simp

def addRow (r : Row n) (w : ℤ) (v : Sparse n) : Row n :=
  v.foldl (fun row p => incr row p.1 (w*p.2)) r

lemma dot_addRow (r : Row n) (w : ℤ) (v : Sparse n) (x : Fin n → ℤ) :
    dot x (addRow r w v) = dot x r + w*lin x v := by
  induction v generalizing r with
  | nil => simp [addRow,lin]
  | cons p v ih =>
    change dot x (addRow (incr r p.1 (w*p.2)) w v) = _
    rw [ih,dot_incr]
    simp only [lin,List.map_cons,List.sum_cons]
    ring

def update (M : Mat n) (i : Fin n) (w : ℤ) (v : Sparse n) : Mat n :=
  M.set i.val (addRow M[i.val] w v)

lemma quad_update (M : Mat n) (i : Fin n) (w : ℤ) (v : Sparse n) (x : Fin n → ℤ) :
    quad x (update M i w v) = quad x M + w*lin x v*x i := by
  have he (j : Fin n) : dot x (update M i w v)[j.val] * x j =
      dot x M[j.val]*x j + if i=j then w*lin x v*x i else 0 := by
    by_cases h : i=j
    · subst j
      simp [update,dot_addRow,add_mul]
    have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [update,hn,h]
  simp only [quad,he,sum_add_distrib]
  simp

def outer (M : Mat n) (w : ℤ) (u v : Sparse n) : Mat n :=
  u.foldl (fun A p => update A p.1 (w*p.2) v) M

lemma quad_outer (M : Mat n) (w : ℤ) (u v : Sparse n) (x : Fin n → ℤ) :
    quad x (outer M w u v) = quad x M + w*lin x u*lin x v := by
  induction u generalizing M with
  | nil => simp [outer,lin]
  | cons p u ih =>
    change quad x (outer (update M p.1 (w*p.2) v) w u v) = _
    rw [ih,quad_update]
    simp only [lin,List.map_cons,List.sum_cons]
    ring

def addSquare (M : Mat n) (w : ℤ) (v : Sparse n) : Mat n := outer M w v v

lemma quad_addSquare (M : Mat n) (w : ℤ) (v : Sparse n) (x : Fin n → ℤ) :
    quad x (addSquare M w v) = quad x M + w*(lin x v)^2 := by
  rw [addSquare,quad_outer]
  ring

def norm (M : Mat n) : ℤ :=
  ((List.finRange n).map (fun i => ((List.finRange n).map (fun j => |M[i.val][j.val]|)).sum)).sum

lemma norm_eq (M : Mat n) : norm M = ∑ i : Fin n, ∑ j : Fin n, |M[i.val][j.val]| := by
  simp only [norm, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

lemma norm_lower (M : Mat n) (x : Fin n → ℤ) (hx : ∀ i, x i = 1 ∨ x i = -1) :
    -norm M ≤ quad x M := by
  simp only [norm_eq,quad,dot,Finset.sum_mul,← Finset.sum_neg_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rcases hx i with h|h <;> rcases hx j with h'|h' <;>
    rw [h,h'] <;> simp only [mul_neg,mul_one,neg_neg,abs_eq_max_neg] <;> omega

end Erdos176.Cert
