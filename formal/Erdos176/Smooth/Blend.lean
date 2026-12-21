import Erdos176.Smooth.Stencil

/-! Quadratic bounds for two pairs of cyclic translates. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def bil (H J : Circle k → Circle k → ℤ) :=
  ∑ d : Circle k, ∑ b : Circle k, H b d * J b d

def tick (k : ℕ) (f : ℕ → ℤ) (i j : ℕ) :=
  if i=j then ((k:ℤ)+1)*energy k f else 0

lemma diff (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hi : i < k+1) (hj : j < k+1) :
    corr k f i j ≤ tick k f i j + 4*((k:ℤ)+1)^2 ∧
    corr k f (-(i:Circle k)) (-j) ≤ tick k f i j + 4*((k:ℤ)+1)^2 := by
  by_cases h : i=j
  · subst j
    rw [corr_diag,corr_diag,tick,if_pos rfl]
    constructor <;> exact le_add_of_nonneg_right (by positivity)
  have hn : (i:Circle k) ≠ j := by
    intro he
    have hh := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at hh
    exact h hh
  rw [tick,if_neg h,zero_add]
  exact ⟨(corr_other safe hk hn).2,(corr_other safe hk (show -(i:Circle k) ≠ -(j:Circle k) from fun he => hn (neg_injective he))).2⟩

lemma apart (hi : 0 < i+j) (hj : i+j < k+1) :
    (i:Circle k) ≠ -(j:Circle k) := by
  intro he
  have hh : ((i+j:ℕ):Circle k)=0 := by rw [Nat.cast_add,he,neg_add_cancel]
  have hx := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt hj,ZMod.val_zero] at hx
  omega

lemma slots_bil (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hl : 2*L ≤ k)
    (hi : i<L) (hj : j<L) :
    bil (slots (V k f) i) (slots (V k f) j) ≤ 2*tick k f i j+16*((k:ℤ)+1)^2 := by
  have h1 := (diff safe hk (by omega : i < k+1) (by omega : j < k+1)).1
  have h2 := (diff safe hk (by omega : i+1 < k+1) (by omega : j+1 < k+1)).2
  have h3 := (corr_other safe hk (apart (by omega : 0 < i + (j+1)) (by omega : i+(j+1) < k+1))).2
  have h4 := (corr_other safe hk (apart (by omega : 0 < j + (i+1)) (by omega : j+(i+1) < k+1)).symm).2
  have he : bil (slots (V k f) i) (slots (V k f) j) =
      corr k f i j + corr k f i (-↑(j+1:ℕ)) + corr k f (-↑(i+1:ℕ)) j +
      corr k f (-↑(i+1:ℕ)) (-↑(j+1:ℕ)) := by
    simp only [bil,slots,corr,add_mul,mul_add,sum_add_distrib,neg_mul,
      ← sub_eq_add_neg,Nat.cast_succ]
    ring
  rw [he]
  have ht : tick k f (i+1) (j+1) = tick k f i j := by simp [tick]
  rw [ht] at h2
  linarith only [h1,h2,h3,h4]

lemma delta_bil (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hl : 2*L ≤ k)
    (hi : i<L) (hj : j<L) :
    bil (delta (V k f) i) (delta (V k f) j) ≤ 2*tick k f i j+8*((k:ℤ)+1)^2 := by
  obtain ⟨h1,h2⟩ := diff safe hk (by omega : i+1 < k+1) (by omega : j+1 < k+1)
  have hh := apart (by omega : 0 < (i+1)+(j+1)) (by omega : (i+1)+(j+1) < k+1)
  have hh' := apart (by omega : 0 < (j+1)+(i+1)) (by omega : (j+1)+(i+1) < k+1)
  have h3 := (corr_other safe hk hh).1
  have h4 := (corr_other safe hk hh'.symm).1
  have he : bil (delta (V k f) i) (delta (V k f) j) =
      corr k f (-↑(i+1:ℕ)) (-↑(j+1:ℕ)) - corr k f (-↑(i+1:ℕ)) (j+1:ℕ) -
      corr k f (i+1:ℕ) (-↑(j+1:ℕ)) + corr k f (i+1:ℕ) (j+1:ℕ) := by
    simp only [bil,delta,corr,sub_mul,mul_sub,sum_sub_distrib,neg_mul,
      ← sub_eq_add_neg,Nat.cast_succ]
    ring
  rw [he]
  have ht : tick k f (i+1) (j+1) = tick k f i j := by simp [tick]
  rw [ht] at h1 h2
  linarith only [h1,h2,h3,h4]

end Erdos176.Smooth
