import Erdos176.Residual.Field

/-!
Projecting after subtracting the average of the two ends eliminates the
unknown norm of the original window sum. All quantities are integers.
-/
namespace Erdos176.Residual
open Finset Four Stability Cycle Center
variable {k h i j L M : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def sweep (k L : ℕ) (u : ℕ → ℤ) (f : ℕ → ℤ) (P : ℤ × ℤ) :=
  ∑ i ∈ range L, u i * pair k i f P

def resid (k L : ℕ) (u : ℕ → ℤ) (A : ℤ) (f : ℕ → ℤ) (P : ℤ × ℤ) :=
  2*A*zsum k f P - sweep k L u f P

def delay (L : ℕ) (u : ℕ → ℤ) := ∑ i ∈ range L, u i * i
def mass (L : ℕ) (u : ℕ → ℤ) := ∑ i ∈ range L, (u i)^2
def overlap (L : ℕ) (u : ℕ → ℤ) :=
  ∑ i ∈ range L, ∑ j ∈ range L, u i * u j * (min i j : ℕ)

variable {u : ℕ → ℤ} {A : ℤ}

lemma sweep_dot (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hl : 2*L ≤ k+1)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i = A) :
    2*A*budget k f - 8*(k:ℤ)^2*delay L u ≤
      ∑ P ∈ field k, zsum k f P * sweep k L u f P := by
  have he (P : ℤ × ℤ) (i : ℕ) :
      zsum k f P * (u i * pair k i f P) = u i * (zsum k f P * pair k i f P) := by ring
  simp only [sweep,mul_sum,he]
  rw [sum_comm]
  have h (i : ℕ) (hi : i ∈ range L) :
      u i*(2*budget k f) - 8*(k:ℤ)^2*(u i*i) ≤
      ∑ P ∈ field k, u i * (zsum k f P * pair k i f P) := by
    have hh : i ≤ k := by have := mem_range.mp hi;omega
    rw [← mul_sum,pair_corr hk hh]
    linarith only [mul_le_mul_of_nonneg_left (drift_lower safe hk i hh) (hu i)]
  have hs := sum_le_sum h
  simp only [sum_sub_distrib,← sum_mul,← mul_sum,ha] at hs
  simp only [delay,← mul_sum]
  linarith only [hs]

lemma sweep_norm (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hl : 2*L ≤ k+1)
    (hu : ∀ i, 0 ≤ u i) :
    (∑ P ∈ field k, sweep k L u f P ^2) ≤
      2*(k:ℤ)^2*((k-1:ℤ)*mass L u+4*overlap L u) := by
  let term (i j : ℕ) (P : ℤ × ℤ) :=
    (u i * pair k i f P) * (u j * pair k j f P)
  have he : (∑ P ∈ field k, sweep k L u f P ^2) =
      ∑ i ∈ range L, ∑ j ∈ range L, ∑ P ∈ field k, term i j P := by
    simp only [sweep,sq,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hb (i : ℕ) (hi : i ∈ range L) (j : ℕ) (hj : j ∈ range L) :
      (∑ P ∈ field k, term i j P) ≤ 2*(k:ℤ)^2*
        (((k:ℤ)-1)*(if i=j then (u i)^2 else 0)+4*(u i*u j*(min i j : ℕ))) := by
    rw [mem_range] at hi hj
    have hij : i+j < k := by omega
    have hh (P : ℤ × ℤ) : term i j P = (u i*u j)*(pair k i f P*pair k j f P) := by
      unfold term;ring
    simp only [hh,← mul_sum,pair_pair hk (by omega : i ≤ k) (by omega : j ≤ k)]
    have gt := mul_le_mul_of_nonneg_left
      (add_le_add (near_twin safe i j hij) (cross_twin safe i j hij)) (mul_nonneg (hu i) (hu j))
    split_ifs at * with h
    · subst j;linarith only [gt]
    · linarith only [gt]
  have hs := sum_le_sum (s:=range L) (fun i hi => sum_le_sum (hb i hi))
  have hd (i : ℕ) (hi : i ∈ range L) :
      (∑ j ∈ range L, if i=j then (u i)^2 else 0) = (u i)^2 := by simp [hi]
  rw [he]
  simp only [← mul_sum,sum_add_distrib] at hs
  rw [sum_congr rfl hd] at hs
  exact hs

theorem norm_bound (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hl : 2*L ≤ k+1)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i = A) (ha' : 0 ≤ A) :
    (∑ P ∈ field k, resid k L u A f P ^2) ≤
      2*(k:ℤ)^2*((k-1:ℤ)*mass L u+4*overlap L u+16*A*delay L u) := by
  have he (P : ℤ × ℤ) : resid k L u A f P ^2 =
      4*A^2*zsum k f P^2 - 4*A*(zsum k f P * sweep k L u f P) + sweep k L u f P^2 := by
    unfold resid; ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,energy hk]
  linarith only [sweep_norm safe hk hl hu,
    mul_le_mul_of_nonneg_left (sweep_dot safe hk hl hu ha) ha']

end Erdos176.Residual
