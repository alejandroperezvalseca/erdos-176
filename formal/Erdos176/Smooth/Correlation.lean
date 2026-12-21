import Erdos176.Smooth.Cosets
import Erdos176.Center.Squares

/-! Complete the sum over all steps, including zero, before separating two translates. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def energy (k : ℕ) (f : ℕ → ℤ) := ∑ b : Circle k, (V k f b)^2

lemma variance_eq (hk : 1 ≤ k) (f : ℕ → ℤ) :
    variance k 0 f + energy k f = ((k:ℤ)+1)*((k:ℤ)-1)^2 := by
  let T (b : Circle k) := spread k 0 f b.val
  have he : variance k 0 f = ∑ b : Circle k, T b := by
    rw [← Grid.sum_range_cycle T]
    exact sum_congr rfl fun b hb => by
      unfold T
      rw [ZMod.val_natCast_of_lt (mem_range.mp hb)]
  have hs (b : Circle k) : T b + (V k f b)^2 = ((k:ℤ)-1)^2 := by
    simp only [T,spread,V,height_int (by omega : 2*0 < k),Nat.cast_zero,mul_zero,
      sub_zero,sub_add_cancel]
  rw [he,energy,← sum_add_distrib]
  simp only [hs,sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

lemma square_full (s : Circle k) (f : ℕ → ℤ) :
    ((k:ℤ)+1)*(∑ b : Circle k, V k f b * full k f s b) =
      ∑ b : Circle k, (full k f s b)^2 := by
  have he (d : Circle k) :
      (∑ b : Circle k, V k f (b+s*d)*full k f s b) =
      ∑ b : Circle k, V k f b*full k f s b := by
    refine Fintype.sum_equiv (Equiv.addRight (s*d)) _ _ ?_
    intro b
    change _ = V k f (b+s*d)*full k f s (b+s*d)
    rw [full_move]
  let X := ∑ b : Circle k, V k f b*full k f s b
  calc
    _ = ∑ _ : Circle k, X := by
      rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _ = ∑ d : Circle k, ∑ b : Circle k, V k f (b+s*d)*full k f s b :=
      sum_congr rfl (fun d _ => (he d).symm)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl (fun b _ => by rw [← sum_mul,sq];rfl)

def cov (k : ℕ) (f : ℕ → ℤ) (s : Circle k) :=
  ∑ b : Circle k, V k f b * full k f s b

lemma cov_zero (k : ℕ) (f : ℕ → ℤ) :
    cov k f 0 = ((k:ℤ)+1)*energy k f := by
  simp only [cov,full,energy,zero_mul,add_zero,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_sum]
  exact sum_congr rfl fun b _ => by ring

lemma cov_bounds (safe : Safe (k^2) k f) (hk : 2 ≤ k)
    {s : Circle k} (hn : s ≠ 0) : 0 ≤ cov k f s ∧ cov k f s ≤ 4*((k:ℤ)+1)^2 := by
  have hs := square_full s f
  have hp : (0:ℤ) < k+1 := by positivity
  unfold cov
  constructor
  · apply nonneg_of_mul_nonneg_right _ hp
    rw [hs]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ hp
  rw [hs]
  have hu (b : Circle k) (_ : b ∈ univ) : (full k f s b)^2 ≤ (2*((k:ℤ)+1))^2 := by
    have hh := full_bound safe hk hn b
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hh 2
  have he := sum_le_sum hu
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at he
  linarith only [he]

def corr (k : ℕ) (f : ℕ → ℤ) (u v : Circle k) :=
  ∑ d : Circle k, ∑ b : Circle k, V k f (b+u*d)*V k f (b+v*d)

lemma shifted (k : ℕ) (f : ℕ → ℤ) (u v : Circle k) :
    corr k f u v = cov k f (v-u) := by
  simp only [corr,cov,full,mul_sum]
  rw [sum_comm (f:=fun b d => V k f b*V k f (b+(v-u)*d))]
  refine sum_congr rfl (fun d _ => ?_)
  refine Fintype.sum_equiv (Equiv.addRight (u*d)) _ _ ?_
  intro b
  change _ = V k f (b+u*d)*V k f (b+u*d+(v-u)*d)
  rw [show b+u*d+(v-u)*d=b+v*d by ring]

lemma corr_diag (k : ℕ) (f : ℕ → ℤ) (u : Circle k) :
    corr k f u u = ((k:ℤ)+1)*energy k f := by
  rw [shifted,sub_self,cov_zero]

lemma corr_other (safe : Safe (k^2) k f) (hk : 2 ≤ k)
    {u v : Circle k} (hu : u ≠ v) : 0 ≤ corr k f u v ∧ corr k f u v ≤ 4*((k:ℤ)+1)^2 := by
  rw [shifted]
  exact cov_bounds safe hk (sub_ne_zero.mpr hu.symm)

end Erdos176.Smooth
