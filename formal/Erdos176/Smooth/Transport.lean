import Erdos176.Smooth.BoundaryTerm

/-! Combine the interior cancellation, the exposed sites and the cyclic flux estimate. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def potential (k L : ℕ) (u : ℕ → ℤ) (f : ℕ → ℤ) :=
  lift (kernel L u (V k f))

def variation (k L : ℕ) (u : ℕ → ℤ) (A : ℤ) (f : ℕ → ℤ) (P : ℤ × ℤ) :=
  A*(V k f P.1+V k f (flipped k P).1)-potential k L u f P

def flux_cost (k L : ℕ) (u : ℕ → ℤ) (E : ℤ) :=
  2*((k:ℤ)+1)*E*Residual.mass L (tail L u)+8*((k:ℤ)+1)^2*(∑ i ∈ range L, tail L u i)^2

def drift_cost (k L : ℕ) (u : ℕ → ℤ) (A C D W E : ℤ) :=
  C^2*(((k:ℤ)^2+4*k+8)*((k:ℤ)-1)^2+3*((k:ℤ)-1)*W)+
  D^2*flux_cost k L u E + 8*C*D*A*((k:ℤ)+1)*((k:ℤ)-1)^2

variable {u : ℕ → ℤ} {A C D : ℤ}

lemma potential_flip (k L : ℕ) (u : ℕ → ℤ) (f : ℕ → ℤ) (P : ℤ × ℤ) :
    potential k L u f (flipped k P)=potential k L u f P := by
  unfold potential lift
  rw [flip_cast]
  change kernel _ _ _ _ ((-P.2:ℤ):Circle k) = _
  rw [Int.cast_neg,kernel_flip]

theorem transport (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hl : 2*L≤k)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A)
    (hc : 0 ≤ C) (hd : 0 ≤ D) :
    C*D*((k:ℤ)-1)*(∑ P ∈ field k, zsum k f P*variation k L u A f P) ≤
      drift_cost k L u A C D (variance k 0 f) (energy k f) := by
  let G := flux L u (V k f)
  have hk' : 1 ≤ k := by omega
  have he (P : ℤ × ℤ) : variation k L u A f P = lift G P-G ((P.1:Circle k)-P.2) P.2 := by
    rw [variation,flip_cast]
    exact (derivative L u _ P.1 P.2 ha).symm
  have hn : ∀ b d, G b (-d) = -G b d := flux_neg L u _
  have hx : ∀ b, |G b b-G 0 b| ≤ 4*A*((k:ℤ)-1) := flux_change safe.sign hk' hu ha
  have hr := row_term safe.sign hk' hc hd hn (flux_zero L u _) (flux_orthogonal L u _)
  have hb := boundary_term safe hk' hx
  have hf : bil G G ≤ flux_cost k L u (energy k f) := flux_estimate safe hk hl hu
  simp only [he]
  rw [twice_sum hk' f hn,drift_cost]
  have hq : (0:ℤ) ≤ k-1 := by omega
  linarith only [hr,mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*C*D*((k:ℤ)-1) by positivity),
    mul_le_mul_of_nonneg_left hf (sq_nonneg D)]

end Erdos176.Smooth
