import Erdos176.Coupling.Shift

/-! Subtract three copies of the endpoint vector and retain the resulting correlation. -/
namespace Erdos176.Coupling
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def mixture (A q : ℤ) (Z H J Y : Smooth.Vector) : Smooth.Vector :=
  fun P => 6*A*q*Z P-3*A*H P+A*J P-3*Y P

def probe (k L : ℕ) (u : ℕ → ℤ) (A : ℤ) (f : ℕ → ℤ) :=
  mixture A ((k:ℤ)-1) (zsum k f) (ends k f) (beyond k f) (potential k L u f)

lemma probe_flip (k L : ℕ) (u : ℕ → ℤ) (A : ℤ) (f : ℕ → ℤ) (P : ℤ × ℤ) :
    probe k L u A f (flipped k P)=probe k L u A f P := by
  simp only [probe,mixture,ends,beyond,both_flip,potential_flip,z_flip]

lemma expand (k : ℕ) (A q : ℤ) (Z H J Y : Smooth.Vector) :
    bracket k (mixture A q Z H J Y) (mixture A q Z H J Y) =
      36*A*q*(A*q*bracket k Z Z-A*bracket k Z H-bracket k Z Y)
      -12*A^2*q*(bracket k Z H-bracket k Z J)
      +12*A^2*q*bracket k Z H+9*A^2*bracket k H H+A^2*bracket k J J+9*bracket k Y Y
      -6*A^2*bracket k J H+18*A*bracket k H Y-6*A*bracket k J Y := by
  simp only [bracket,mixture,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun P _ => by ring

variable {u : ℕ → ℤ} {A C D H J : ℤ}

lemma rest_bound (safe : Safe (k^2) k f) (hk : 3 ≤ k) (hl : 2*L≤k)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A)
    (hh : bracket k (ends k f) (ends k f) ≤ 2*((k:ℤ)-1)*((k:ℤ)+2)*variance k 0 f-H)
    (hj : bracket k (beyond k f) (beyond k f) ≤ 4*((k:ℤ)-2)*((k:ℤ)-1)*variance k 0 f-J) :
    bracket k (probe k L u A f) (probe k L u A f) ≤
      36*A*((k:ℤ)-1)*(A*((k:ℤ)-1)*bracket k (zsum k f) (zsum k f)-
        A*bracket k (zsum k f) (ends k f)-bracket k (zsum k f) (potential k L u f))
      +constant_part k L u A (variance k 0 f) (Smooth.energy k f)-
      A^2*(((k:ℤ)-1)*((14*((k:ℤ)-1)+90)*variance k 0 f-
        12*bracket k (zsum k f) (ends k f))+9*H+J) := by
  have ha' : 0 ≤ A := ha ▸ sum_nonneg (fun _ _ => hu _)
  have hk' : 1 ≤ k := by omega
  have hq : (0:ℤ) ≤ k-1 := by omega
  have h1 := mul_le_mul_of_nonneg_left (outer_gain safe hk') (mul_nonneg (sq_nonneg A) hq)
  have h2 := mul_le_mul_of_nonneg_left hh (sq_nonneg A)
  have h3 := mul_le_mul_of_nonneg_left hj (sq_nonneg A)
  have h4 := kernel_mass safe (by omega) hl hu ha
  have h5 := mul_le_mul_of_nonneg_left (end_cross safe hk') (sq_nonneg A)
  have h6 := mul_le_mul_of_nonneg_left (ends_potential safe.sign hk' hu ha) ha'
  have h7 := mul_le_mul_of_nonneg_left (beyond_potential safe.sign hk' hu ha) ha'
  rw [probe,expand,constant_part]
  have h4' : bracket k (potential k L u f) (potential k L u f) ≤
      ((k:ℤ)-1)*((2*((k:ℤ)+1)*Residual.mass L u-4*A^2)*Smooth.energy k f+16*((k:ℤ)+1)^2*A^2) := by
    simpa only [bracket,potential,sq] using h4
  linarith only [h1,h2,h3,h4',h5,h6,h7]

theorem norm_bound (safe : Safe (k^2) k f) (hk : 3 ≤ k) (hl : 2*L≤k)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hh : bracket k (ends k f) (ends k f) ≤ 2*((k:ℤ)-1)*((k:ℤ)+2)*variance k 0 f-H)
    (hj : bracket k (beyond k f) (beyond k f) ≤ 4*((k:ℤ)-2)*((k:ℤ)-1)*variance k 0 f-J) :
    C*D*bracket k (probe k L u A f) (probe k L u A f) ≤
      allowance k L u A C D (variance k 0 f) (Smooth.energy k f)-
      C*D*A^2*(((k:ℤ)-1)*((14*((k:ℤ)-1)+90)*variance k 0 f-
        12*bracket k (zsum k f) (ends k f))+9*H+J) := by
  have ha' : 0 ≤ A := ha ▸ sum_nonneg (fun _ _ => hu _)
  have h1 := mul_le_mul_of_nonneg_left (rest_bound safe hk hl hu ha hh hj) (mul_nonneg hc hd)
  have h2 := mul_le_mul_of_nonneg_left (cancel_bound safe (by omega) hl hu ha hc hd) ha'
  rw [allowance]
  linarith only [h1,h2]

end Erdos176.Coupling
