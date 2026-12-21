import Erdos176.Layers.Signal

/-! The terms for positive incoming slots cancel in the projection square. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {u v : ℕ → ℤ} {A B C D R : ℤ}

def capacity (k M : ℕ) (B : ℤ) (v : ℕ → ℤ) (f : ℕ → ℤ) (j : ℕ) :=
  costW k M v j*variance k j f-costA k M v j*balance k j f+2*k*B*(v j*past k M j f)

def part (k M : ℕ) (B : ℤ) (v : ℕ → ℤ) (f : ℕ → ℤ) (j : ℕ) :=
  (k:ℤ)*B*v j*(3*reading k j f-48*variance k j f-drop k j)-
    12*(costW k M v j*variance k j f-costA k M v j*balance k j f)

lemma projected (safe : Safe (k^2) k f) (hk : 3 ≤ k) (hm : 2*M ≤ k)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A)
    (hv : ∀ i, 0 ≤ v i) (hz : v 0=0) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hr : C*D*bracket k (Coupling.probe k L u A f) (Coupling.probe k L u A f) ≤ R)
    (ht : (∑ P ∈ field k, Mirror.both k M v f P ^2) ≤
      2*∑ j ∈ range M, capacity k M B v f j) :
    6*C*D*A^2*((k:ℤ)-1)^2*
      ((∑ j ∈ range M, part k M B v f j)+k*B*∑ j ∈ range M, v j*credit k M j f) ≤
    B^2*(k:ℤ)^2*R := by
  let T := Mirror.both k M v f
  let H := Coupling.probe k L u A f
  let q := (k:ℤ)-1
  have ha' : 0 ≤ A := ha ▸ sum_nonneg (fun _ _ => hu _)
  have hq : 0 ≤ q := by unfold q;omega
  have h1 := weighted safe (by omega) hm hu ha hv hz
  have hs (P : ℤ × ℤ) (_ : P ∈ field k) :
      0 ≤ B^2*(k:ℤ)^2*(H P*H P) + 36*A^2*q^2*T P^2 - 12*A*q*B*k*(T P*H P) := by
    linarith only [sq_nonneg (B*k*H P-6*A*q*T P)]
  have h0 := sum_nonneg hs
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h0
  have he : (∑ j ∈ range M, part k M B v f j)+k*B*(∑ j ∈ range M, v j*credit k M j f) =
      k*B*(∑ j ∈ range M, v j*signalValue k M j f)-12*∑ j ∈ range M, capacity k M B v f j := by
    rw [mul_sum,← sum_add_distrib,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold part signalValue capacity
    ring
  rw [he]
  have ha0 := mul_le_mul_of_nonneg_left h0 (mul_nonneg hc hd)
  have ha1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C*D*A*q*B*k by positivity)
  have ha2 := mul_le_mul_of_nonneg_left hr (sq_nonneg (B*(k:ℤ)))
  have ha3 := mul_le_mul_of_nonneg_left ht (show 0 ≤ C*D*A^2*q^2 by positivity)
  simp only [bracket,H,T,q] at ha0 ha1 ha2 ha3
  linarith only [ha0,ha1,ha2,ha3]

end Erdos176.Layers
