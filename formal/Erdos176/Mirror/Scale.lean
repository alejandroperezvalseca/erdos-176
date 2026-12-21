import Erdos176.Mirror.Project

/-! Scale one finite list of coefficients from K to every k at least K. -/
namespace Erdos176.Mirror
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 850000
open Residual
variable {u v : ℕ → ℤ} {e : ℕ → ℕ} {A B : ℤ}

def charge (K M : ℕ) (u v : ℕ → ℤ) (e : ℕ → ℕ) (A B : ℤ) (j : ℕ) :=
  v j*(B*(A*(53*(K:ℤ)-144-448*j)-64*K*u j)-64*A*(K*v j+penalty M e v j))

lemma score_ge (hk : K ≤ k) (hu : 0 ≤ u j) (ha : 0 ≤ A) (hv : ∀ i, 0 ≤ v i)
    (hb : 0 ≤ B) :
    (k:ℤ)*charge K M u v e A B j ≤ 16*K*score k M u v e A B (slack k) j := by
  have hz : 5*(k:ℤ)-144 ≤ 16*slack k := by unfold slack;omega
  have hn : (K:ℤ) ≤ k := by omega
  have hvj := hv j
  have hp : 0 ≤ penalty M e v j :=
    mul_nonneg (by decide) <| sum_nonneg fun i _ => mul_nonneg (hv i) (rate_nonneg _ _ _)
  unfold charge score Residual.gain bill
  linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ (K:ℤ)*B*A*v j by positivity),
    mul_le_mul_of_nonneg_right hn
      (show 0 ≤ A*v j*(B*(144+448*(j:ℤ))+64*penalty M e v j) by positivity),
    show 0 ≤ (K:ℤ)*B*v j*u j by positivity]

theorem exclude (safe : Safe (k^2) k f) (hK : 70 ≤ K) (hk : K ≤ k)
    (hM : 288*M+560 ≤ 31*K) (hL : 2*L ≤ K+1)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i = A)
    (ha' : 0 ≤ A) (hd : 0 ≤ d)
    (hv0 : ∀ i, 0 ≤ v i) (hb : 0 ≤ B)
    (he : ∀ i ∈ range M, i ≤ e i ∧ K^2 ≤ (K-i)*(K+e i))
    (w : ℕ → ℤ) (hf : ∀ j ∈ range M, 0 ≤ charge K M u v e A B j)
    (hv : ∀ j<M, (k:ℤ)^3*w j ≤ d*K^3*variance k j f)
    (h : 16*B^2*d*K^3*cap K L u A < A*(∑ j ∈ range M, charge K M u v e A B j*w j)) : False := by
  have hr (i : ℕ) (hi : i<M) : k^2 ≤ (k-i)*(k+e i) := by
    obtain ⟨hl,hu'⟩ := he i (mem_range.mpr hi)
    have h1 := mul_nonneg (show (0:ℤ) ≤ k-(K:ℤ) by omega)
      (show (0:ℤ) ≤ (e i:ℤ)-i by omega)
    have h2 : (K:ℤ)^2 ≤ ((K:ℤ)-i)*(K+e i) := by
      rw [← Nat.cast_sub (by omega : i ≤ K)]
      exact_mod_cast hu'
    have h3 : (k:ℤ)^2 ≤ ((k:ℤ)-i)*(k+e i) := by linarith only [h1,h2]
    rw [← Nat.cast_sub (by omega : i ≤ k)] at h3
    exact_mod_cast h3
  have hp := project safe (by omega) (by omega : 4*M ≤ k+1)
    (by omega : 2*L ≤ k+1) hu ha ha' hv0 hb hr (valid_slack (by omega)) (by unfold slack;omega)
  have hh (j : ℕ) (hj : j ∈ range M) :
      (k:ℤ)^4*(charge K M u v e A B j*w j) ≤
        16*d*K^4*(score k M u v e A B (slack k) j*variance k j f) := by
    have h1 := mul_le_mul_of_nonneg_left (hv j (mem_range.mp hj))
      (mul_nonneg (Nat.cast_nonneg (α:=ℤ) k) (hf j hj))
    have h2 := mul_le_mul_of_nonneg_right (score_ge (M:=M) (e:=e) hk (hu j) ha' hv0 hb)
      (show 0 ≤ d*K^3*variance k j f from
        mul_nonneg (by positivity) (var_pos safe.sign _ _))
    linarith only [h1,h2]
  have hs := sum_le_sum hh
  rw [← mul_sum,← mul_sum] at hs
  have hl := mul_le_mul_of_nonneg_left hs ha'
  have hu' := mul_le_mul_of_nonneg_left hp (show 0 ≤ 16*d*K^4 by positivity)
  have hc := mul_le_mul_of_nonneg_left (cost_le (L:=L) hk hu ha')
    (show 0 ≤ 16*B^2*d*K^3*k^3 by positivity)
  have hk' : 0 < k := by omega
  have ht := mul_lt_mul_of_pos_left h (show 0 < (k:ℤ)^4 by positivity)
  linarith only [ht,hl,hu',hc]

end Erdos176.Mirror

#print axioms Erdos176.Mirror.exclude
