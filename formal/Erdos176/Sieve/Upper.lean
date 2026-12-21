import Erdos176.Sieve.Weights

/-! An upper bound for survivors in a finite interval. -/
namespace Erdos176.Sieve
open Finset
variable {a b d e i j k m n p q r s t u x y z N X Y Z : ℕ}
set_option maxHeartbeats 850000

lemma mass_one (hz : 1≤Z) : 1 ≤ mass Z := by
  have hh : 1∈moduli Z := by simp [moduli]; omega
  have he : coeff 1=1 := by simp [coeff]
  rw [← he]
  exact single_le_sum (f:=coeff) (fun d _ => coeff_pos d) hh

lemma upper (hz : 1≤Z) (hN : (Z+1)^4≤N) {A : Finset ℕ}
    (hs : A ⊆ range N) (ha : ∀ a ∈ A, survives Z a) :
    (A.card:ℚ)*mass Z ≤ 2*N := by
  have he : (A.card:ℚ)*(mass Z)^2≤(N:ℚ)*mass Z+((Z:ℚ)+1)^4 := by
    have hu := sum_le_sum_of_subset_of_nonneg (f:=fun a => (sample Z a)^2) hs
      (fun a _ _ => sq_nonneg _)
    have hh := hu.trans (sample_square N Z)
    rwa [sum_congr rfl (fun a h => congrArg (fun x : ℚ => x^2) (survivor (ha a h))),
      sum_const,nsmul_eq_mul] at hh
  have hp := mass_one hz
  have hl : ((Z:ℚ)+1)^4 ≤ N := by exact_mod_cast hN
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<mass Z by linarith only [hp])
  linarith only [he,hl,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℚ) N)]

end Erdos176.Sieve
