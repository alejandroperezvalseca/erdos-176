import Erdos176.Goss.Reflection
import Erdos176.Moment

/-!
The matrix of the progression squares. Coordinates are zero-based in the
matrix and one-based in the ambient theorem about finite sign sequences.
-/

namespace Erdos176.Goss.Pivots
open Finset
set_option maxHeartbeats 650000

def visits (k a d i : ℕ) : ℤ :=
  ∑ r ∈ range k, if a + r*d = i then (1:ℤ) else 0

def window (k a d : ℕ) : Block := fun i j => visits k a d i * visits k a d j

def regular (k : ℕ) : Block := fun i j =>
  ∑ d ∈ range k, ∑ a ∈ range (k^2 - (k-1)*(d+1)), window k a (d+1) i j

/-- All but the last progression use weight u. The last progression,
with difference k+1, has weight w. Subtract the diagonal D. -/
def weighted (k : ℕ) (u w : ℤ) (D : ℕ → ℤ) : Block := fun i j =>
  u * regular k i j + w * window k 0 (k+1) i j - (if i = j then D i else 0)

def coords (f : ℕ → ℤ) (i : ℕ) := f (i+1)

lemma visits_dot {k n a d : ℕ} (f : ℕ → ℤ) (ha : a+(k-1)*d < n) :
    (∑ i ∈ range n, visits k a d i * coords f i) = ap k f (a+1) d := by
  unfold visits ap
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [mem_range] at hr
  have he := Nat.mul_le_mul_right d (show r ≤ k-1 by omega)
  have hk : a+r*d ∈ range n := mem_range.mpr (by omega)
  simp [ite_mul, hk, coords, show a+r*d+1=a+1+r*d by omega]

lemma eval_window {k n a d : ℕ} (f : ℕ → ℤ) (ha : a+(k-1)*d < n) :
    value n (window k a d) (coords f) = (ap k f (a+1) d)^2 := by
  rw [← visits_dot f ha, sq, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold window
  ring

lemma eval_sum (n m : ℕ) (A : ℕ → Block) (x : ℕ → ℤ) :
    value n (fun i j => ∑ a ∈ range m, A a i j) x =
      ∑ a ∈ range m, value n (A a) x := by
  unfold value
  simp only [sum_mul]
  rw [sum_comm (s := range m)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

lemma eval_regular (k : ℕ) (f : ℕ → ℤ) :
    value (k^2) (regular k) (coords f) =
      ∑ d ∈ range k, ∑ a ∈ range (k^2 - (k-1)*(d+1)), ap k f (a+1) (d+1) ^ 2 := by
  have ht (d : ℕ) : value (k^2)
      (fun i j => ∑ a ∈ range (k^2 - (k-1)*(d+1)), window k a (d+1) i j) (coords f) =
      ∑ a ∈ range (k^2 - (k-1)*(d+1)), ap k f (a+1) (d+1) ^ 2 := by
    rw [eval_sum _ _ (fun a => window k a (d+1))]
    apply sum_congr rfl
    intro a ha
    rw [mem_range] at ha
    exact eval_window f (by omega)
  exact (eval_sum (k^2) k (fun d i j =>
    ∑ a ∈ range (k^2 - (k-1)*(d+1)), window k a (d+1) i j) (coords f)).trans
    (sum_congr rfl (fun d _ => ht d))

lemma last_start {k : ℕ} (hk : 1 ≤ k) : (k-1)*(k+1)+1 = k^2 := by
  rw [Nat.sub_mul,one_mul,Nat.mul_add,mul_one,sq]
  have : 0 < k*k := Nat.mul_pos hk hk
  omega

lemma eval_weighted (k : ℕ) (hk : 1 ≤ k) (u w : ℤ) (D f : ℕ → ℤ)
    (hf : ∀ i, 0 < i → i ≤ k^2 → (f i)^2 = 1) :
    value (k^2) (weighted k u w D) (coords f) =
      u * (∑ d ∈ range k, ∑ a ∈ range (k^2 - (k-1)*(d+1)), ap k f (a+1) (d+1)^2) +
      w * ap k f 1 (k+1)^2 - ∑ i ∈ range (k^2), D i := by
  have he : 0 + (k-1)*(k+1) < k^2 := by have := last_start hk; omega
  rw [← eval_regular, ← eval_window f he]
  unfold value weighted
  simp only [sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,mul_sum,mul_assoc]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have hs : coords f i * coords f i = 1 := by
    rw [← sq]
    exact hf _ (by omega) (by omega)
  simp [ite_mul,hi,hs]

/-- Reversal acts on both the starting point and the slot number. -/
lemma visits_flip {k z a d i : ℕ} (hz : k^2 = 2*z+1)
    (ha : a+(k-1)*d < k^2) (hi : i ≤ 2*z) :
    visits k a d (flip z i) = visits k (k^2 - (k-1)*d - 1 - a) d i := by
  unfold visits
  rw [← reverse_sum k (fun r => if a+r*d = flip z i then (1:ℤ) else 0)]
  apply sum_congr rfl
  intro r hr
  rw [mem_range] at hr
  have he := Nat.mul_le_mul_right d (show r ≤ k-1 by omega)
  rw [Nat.sub_mul]
  unfold flip
  split_ifs <;> first | rfl | omega

lemma window_flip {k z a d i j : ℕ} (hz : k^2 = 2*z+1)
    (ha : a+(k-1)*d < k^2) (hi : i ≤ 2*z) (hj : j ≤ 2*z) :
    window k a d (flip z i) (flip z j) = window k (k^2 - (k-1)*d - 1 - a) d i j := by
  unfold window
  rw [visits_flip hz ha hi,visits_flip hz ha hj]

lemma regular_flip {k z : ℕ} (hz : k^2 = 2*z+1) : Centrosymmetric z (regular k) := by
  intro i hi j hj
  apply sum_congr rfl
  intro d _
  refine Eq.trans ?_ (reverse_sum (k^2 - (k-1)*(d+1)) (fun a => window k a (d+1) i j))
  apply sum_congr rfl
  intro a ha
  rw [mem_range] at ha
  exact window_flip hz (by omega) hi hj

lemma weighted_flip {k z : ℕ} (hz : k^2 = 2*z+1) (hk : 1 ≤ k)
    (u w : ℤ) (D : ℕ → ℤ) (hD : ∀ i ≤ 2*z, D (flip z i) = D i) :
    Centrosymmetric z (weighted k u w D) := by
  intro i hi j hj
  have he := last_start hk
  have ha : 0+(k-1)*(k+1) < k^2 := by omega
  have hiff : flip z i = flip z j ↔ i = j := by unfold flip; omega
  unfold weighted
  rw [regular_flip hz i hi j hj, window_flip hz ha hi hj, hD i hi,
    show k^2 - (k-1)*(k+1) - 1 - 0 = 0 by omega]
  simp only [hiff]

end Erdos176.Goss.Pivots
