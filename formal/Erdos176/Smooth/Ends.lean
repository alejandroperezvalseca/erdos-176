import Erdos176.Smooth.Pairing

/-! Cancel the unknown squared norm of the progression sum. Only its final site needs a separate bound. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {P : ℤ × ℤ} {u : ℕ → ℤ} {A C D : ℤ}

lemma endpoint (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hP : P ∈ field k) :
    zsum k f P ^ 2 ≤ 2*zsum k f P*atIdx f P.1 ∧ |zsum k f P| ≤ 2 := by
  have hh := abs_le.mp (mid_small safe hk hP)
  have he := pow_le_pow_left₀ (abs_nonneg _) (mid_small safe hk hP) 2
  rw [sq_abs,one_pow] at he
  unfold mid at he hh
  rcases at_sign safe.sign P.1 with h|h <;> rw [h] at he hh ⊢ <;>
    exact ⟨by linarith only [he],abs_le.mpr (by omega)⟩

lemma endpoint_error (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hP : P ∈ field k) :
    ((k:ℤ)-1)*zsum k f P^2-2*(zsum k f P*test k 0 f P) ≤
    2*(zsum k f P*V k f P.1)+(if ¬core k 0 P.1 then 8*((k:ℤ)-1) else 0) := by
  obtain ⟨hz,he⟩ := endpoint safe hk hP
  have hb := mul_le_mul_of_nonneg_left hz (show (0:ℤ) ≤ k-1 by omega)
  rw [base_point hk hP]
  by_cases hx : core k 0 P.1
  · rw [if_pos hx,if_neg (not_not.mpr hx),diff_eq hk]
    linarith only [hb]
  rw [if_neg hx,if_pos hx]
  have hc : zsum k f P*contrast k 0 f P.1 ≤ 2*(2*((k:ℤ)-1)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have hm := magnitude_bound safe.sign k 0 P.1
    rw [height_int (by omega : 2*0<k)] at hm
    simp only [Nat.cast_zero,mul_zero,sub_zero] at hm
    exact mul_le_mul he hm (abs_nonneg _) (by decide)
  rw [diff_eq hk] at hc
  linarith only [hc,hb]

lemma outside (hk : 1 ≤ k) (t : ℤ) :
    (∑ P ∈ field k, if ¬core k 0 P.1 then t else 0) = ((k:ℤ)-1)*t := by
  rw [sites k _ hk]
  have he (x : ℤ) (hx : x ∈ square k) :
      (∑ _ ∈ used k x, if ¬core k 0 x then t else 0) =
      if ¬core k 0 x then ((k:ℤ)-1)*t else 0 := by
    rw [sum_const,nsmul_eq_mul,card_used hk (mem_Ico.mp hx),mul_ite,mul_zero]
  dsimp only
  rw [sum_congr rfl he,← sum_filter,last_one hk,sum_singleton]

lemma cancel (safe : Safe (k^2) k f) (hk : 1 ≤ k) (L : ℕ) (u : ℕ → ℤ)
    (ha : 0 ≤ A) :
    A*((k:ℤ)-1)*bracket k (zsum k f) (zsum k f)-
      A*bracket k (zsum k f) (ends k f)-
      bracket k (zsum k f) (potential k L u f) ≤
    bracket k (zsum k f) (variation k L u A f) + 8*A*((k:ℤ)-1)^2 := by
  have he := sum_le_sum (s:=field k) (fun _ hP => endpoint_error safe hk hP)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,outside hk] at he
  let V0 : Vector := fun P => V k f P.1
  have hz : bracket k (zsum k f) (variation k L u A f) =
      A*bracket k (zsum k f) (both k V0)-bracket k (zsum k f) (potential k L u f) := by
    simp only [bracket,variation,V0,both,mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun P _ => by ring
  rw [hz,ends,bracket_both hk _ _ (z_flip _ _),bracket_both hk _ _ (z_flip _ _)]
  simp only [bracket, V0,sq] at he ⊢
  linarith only [mul_le_mul_of_nonneg_left he ha]

theorem cancel_bound (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hl : 2*L≤k)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A)
    (hc : 0 ≤ C) (hd : 0 ≤ D) :
    C*D*((k:ℤ)-1)*(A*((k:ℤ)-1)*bracket k (zsum k f) (zsum k f)-
      A*bracket k (zsum k f) (ends k f)-bracket k (zsum k f) (potential k L u f)) ≤
      drift_cost k L u A C D (variance k 0 f) (energy k f)+8*C*D*A*((k:ℤ)-1)^3 := by
  have hq : (0:ℤ) ≤ k-1 := by omega
  have ha' : 0 ≤ A := ha ▸ sum_nonneg (fun _ _ => hu _)
  have h1 := mul_le_mul_of_nonneg_left (cancel safe (by omega) L u ha')
    (show 0 ≤ C*D*((k:ℤ)-1) by positivity)
  have h2 := transport safe hk hl hu ha hc hd
  unfold bracket at *
  linarith only [h1,h2]

end Erdos176.Smooth
