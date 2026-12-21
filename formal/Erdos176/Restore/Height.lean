import Erdos176.Restore.Omitted

/-! Retain the actual column heights when combining the two orientations. -/
namespace Erdos176.Restore
open Finset Four Stability Cycle Center
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Mirror
variable {v : ℕ → ℤ}

def factor (k : ℕ) (j i : ℕ) : ℤ :=
  (if i < j then (2+2*(rim i:ℤ)) else if j=i then (rim i:ℤ)+i else 2*j)*height k i

def piece (k : ℕ) (i j : ℕ) (f : ℕ → ℤ) :=
  ((if i=j then (k:ℤ)*height k j else 0)+factor k j i)*variance k j f +
    factor k i j*variance k i f

lemma different (safe : Safe (k^2) k f) (hi : i < j) (hj : 4*(j+1) ≤ k+1) :
    align k i j f ≤ piece k i j f := by
  have hh := opposite safe hi.le hj
  have hs := test_cross safe (by omega) (by omega : j ≤ k) hi
  rw [align,sum_add_distrib]
  simp only [piece,factor,if_neg hi.ne,if_neg (not_lt.mpr hi.le),if_pos hi]
  linarith only [hh,hs]

lemma equal_bound (safe : Safe (k^2) k f) (hj : 4*(j+1) ≤ k+1) :
    align k j j f ≤ piece k j j f := by
  have hh := opposite safe le_rfl hj
  have hs := test_diag safe (by omega) (by omega : j ≤ k)
  rw [align,sum_add_distrib]
  simp only [piece,factor,lt_self_iff_false,if_false,if_true]
  simp only [sq] at hs
  linarith only [hh,hs]

lemma align_bound (safe : Safe (k^2) k f) (hm : 4*M ≤ k+1)
    (hi : i<M) (hj : j<M) :
    align k i j f ≤ piece k i j f := by
  rcases lt_trichotomy i j with h|h|h
  · exact different safe h (by omega)
  · subst i; exact equal_bound safe (by omega)
  · rw [swap (by omega)]
    have he : piece k i j f = piece k j i f := by
      simp only [piece,if_neg h.ne,if_neg (Ne.symm h.ne)]
      ring
    rw [he]
    exact different safe h (by omega)

def charge (k M : ℕ) (v : ℕ → ℤ) (j : ℕ) : ℤ :=
  v j*((k:ℤ)*height k j*v j+2*∑ i ∈ range M, v i * factor k j i)

def rounded (k M : ℕ) (v : ℕ → ℤ) (j : ℕ) : ℤ :=
  -((-charge k M v j)/(k:ℤ))

lemma collect (k M : ℕ) (v : ℕ → ℤ) (f : ℕ → ℤ) :
    (∑ j ∈ range M, ∑ i ∈ range M, v j*v i * piece k i j f) =
    ∑ j ∈ range M, charge k M v j*variance k j f := by
  let d (j : ℕ) := v j * ((k:ℤ)*height k j*v j) * variance k j f
  let a (j i : ℕ) := v j*(v i * factor k j i)*variance k j f
  have he (j i : ℕ) : v j*v i * piece k i j f =
      (if i=j then d j else 0)+a j i+a i j := by
    unfold piece d a
    split_ifs with h
    · subst i;ring
    · ring
  simp only [he,sum_add_distrib,sum_ite_eq']
  rw [sum_comm (f:=fun i j => a j i)]
  have hh (j : ℕ) (hj : j ∈ range M) : (if j ∈ range M then d j else 0)=d j :=
    if_pos hj
  rw [sum_congr rfl hh,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [charge,a,← sum_mul,← mul_sum]
  ring

lemma bound (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hm : 4*M ≤ k+1)
    (hv : ∀ i, 0 ≤ v i) :
    (∑ P ∈ field k, both k M v f P ^2) ≤
    2*k*∑ j ∈ range M, rounded k M v j*variance k j f := by
  rw [Mirror.square hk,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by decide : (0:ℤ) ≤ 2)
  calc
    _ ≤ ∑ j ∈ range M, ∑ i ∈ range M, v j*v i * piece k i j f := by
        refine sum_le_sum (fun j hj => sum_le_sum (fun i hi => ?_))
        exact mul_le_mul_of_nonneg_left (align_bound safe hm (mem_range.mp hi)
          (mem_range.mp hj)) (mul_nonneg (hv j) (hv i))
    _ ≤ _ := by
        rw [collect,mul_sum]
        refine sum_le_sum (fun j _ => ?_)
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (var_pos safe.sign k j)
        have he := Int.emod_nonneg (-charge k M v j) (by omega : (k:ℤ)≠0)
        have hh := Int.emod_add_mul_ediv (-charge k M v j) k
        unfold rounded
        linarith only [he,hh]

end Erdos176.Restore
