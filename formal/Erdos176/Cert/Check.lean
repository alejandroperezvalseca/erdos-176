import Erdos176.Cert.Matrix
import Mathlib.Data.Nat.Sqrt

/-! A sufficient certificate for the impossibility of a signing. -/
namespace Erdos176.Cert

variable {n : ℕ}

abbrev Term (n : ℕ) := ℤ × Sparse n

def combine (M : Mat n) (ts : List (Term n)) : Mat n :=
  ts.foldl (fun Q p => addSquare Q p.1 p.2) M

lemma eval_combine (M : Mat n) (ts : List (Term n)) (x : Fin n → ℤ)
    (ht : ∀ p ∈ ts, p.1 * (lin x p.2)^2 ≤ p.1) :
    quad x (combine M ts) ≤ quad x M + (ts.map Prod.fst).sum := by
  induction ts generalizing M with
  | nil => simp [combine]
  | cons p ts ih =>
    change quad x (combine (addSquare M p.1 p.2) ts) ≤ _
    have h := ih (addSquare M p.1 p.2) (fun u hu => ht u (List.mem_cons_of_mem _ hu))
    rw [quad_addSquare] at h
    simp only [List.map_cons,List.sum_cons]
    linarith only [h,ht p (List.mem_cons_self ..)]

/-- Pick a vector using the diagonal and the current column. Any choice is sound. -/
def guess (M : Mat n) (i : Fin n) : Sparse n :=
  let p : ℤ := Nat.sqrt (M[i.val][i.val]).toNat
  ((List.finRange n).drop i.val).map fun j =>
    (j, if j=i then p else (M[j.val][i.val]+p/2)/p)

def residual (M : Mat n) (is : List (Fin n)) : Mat n :=
  is.foldl (fun Q i => addSquare Q (-1) (guess Q i)) M

lemma residual_lower (M : Mat n) (is : List (Fin n)) (x : Fin n → ℤ) :
    quad x (residual M is) ≤ quad x M := by
  induction is generalizing M with
  | nil => exact le_rfl
  | cons i is ih =>
    change quad x (residual (addSquare M (-1) (guess M i)) is) ≤ _
    apply le_trans (ih _)
    rw [quad_addSquare]
    linarith only [sq_nonneg (lin x (guess M i))]

def margin (ts : List (Term n)) : ℤ :=
  -(ts.map Prod.fst).sum - norm (residual (combine (zeroMat n) ts) (List.finRange n))

theorem incompatible (ts : List (Term n)) (hm : 0 < margin ts) (x : Fin n → ℤ)
    (hx : ∀ i, x i = 1 ∨ x i = -1)
    (ht : ∀ p ∈ ts, p.1 * (lin x p.2)^2 ≤ p.1) : False := by
  have ha := eval_combine (zeroMat n) ts x ht
  rw [quad_zero] at ha
  have hb := residual_lower (combine (zeroMat n) ts) (List.finRange n) x
  have hc := norm_lower (residual (combine (zeroMat n) ts) (List.finRange n)) x hx
  unfold margin at hm
  linarith only [ha,hb,hc,hm]

lemma sign_sq {x : ℤ} (hx : x = 1 ∨ x = -1) : x^2 = 1 := by
  rcases hx with rfl|rfl <;> decide

lemma sign_of_sq {x : ℤ} (hx : x^2 = 1) : x = 1 ∨ x = -1 := by
  have h : (x-1)*(x+1) = 0 := by linarith
  rcases mul_eq_zero.mp h with h1|h1 <;> omega

lemma parity (x : Fin n → ℤ) (hx : ∀ i, x i = 1 ∨ x i = -1) (v : Sparse n) :
    lin x v % 2 = (v.map Prod.snd).sum % 2 := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    simp only [lin,List.map_cons,List.sum_cons] at *
    rcases hx p.1 with h|h <;> rw [h] <;> simp only [mul_neg,mul_one] <;> omega

lemma odd_lower (x : Fin n → ℤ) (hx : ∀ i, x i = 1 ∨ x i = -1) (v : Sparse n)
    (hv : (v.map Prod.snd).sum % 2 = 1) : 1 ≤ (lin x v)^2 := by
  have h := (parity x hx v).trans hv
  rcases (show lin x v ≤ -1 ∨ 1 ≤ lin x v by omega) with h1|h1 <;> nlinarith

end Erdos176.Cert
