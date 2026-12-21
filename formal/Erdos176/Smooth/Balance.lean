import Erdos176.Smooth.Deletion

/-! Use part of each coefficient to cancel the unknown variance of the full columns. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def removed (k j : ℕ) : ℤ := 8*((k:ℤ)+1)*j*(k-1-j)

variable {a y' b N : ℕ → ℤ} {S d' U Z : ℤ}

lemma balance_one (W W' fee : ℤ) (ha : b j ≤ d'*W') (hd : 0 ≤ d')
    (hh : W-fee ≤ W') (hy : 0 ≤ y' j) (hu : y' j ≤ S*a j) :
    (S*a j-y' j)*b j - d'*(y' j*fee+S*N j) + d'*y' j*W ≤
      d'*S*(a j*W'-N j) := by
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hh (mul_nonneg hd hy)]

def floorPart (k M : ℕ) (S d' : ℤ) (a b N y' : ℕ → ℤ) :=
  ∑ j ∈ range M, ((S*a j-y' j)*b j - d'*(y' j*removed k j+S*N j))

lemma balance (hs : Period.Signs f) (hm : 2*M ≤ k) (hd : 0 ≤ d')
    (hb : ∀ j<M, b j ≤ d'*variance k j f)
    (hy : ∀ j<M, 0 ≤ y' j ∧ y' j ≤ S*a j)
    (hz : Z ≤ ∑ j ∈ range M, y' j)
    (hp : S*(∑ j ∈ range M, (a j*variance k j f-N j)) ≤ U+Z*variance k 0 f)
    (hc : d'*U < floorPart k M S d' a b N y') : False := by
  have hh (j : ℕ) (hj : j ∈ range M) := by
    have hu := mem_range.mp hj
    exact balance_one (N:=N) _ _ (removed k j) (hb j hu) hd
      (shrink hs (by omega : 2*j<k)) (hy j hu).1 (hy j hu).2
  have he := sum_le_sum hh
  rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum] at he
  unfold floorPart at hc
  linarith only [hc,he,mul_le_mul_of_nonneg_left hp hd,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz (var_pos hs k 0)) hd]

end Erdos176.Smooth
