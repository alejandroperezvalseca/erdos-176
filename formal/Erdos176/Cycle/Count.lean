import Erdos176.Cycle.Cover
import Erdos176.Cycle.Distance

/-! The number of opposite pairs required by the last progression exceeds the total available. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

lemma main_bound (safe : Safe (k^2) k f) (hk : 1 ≤ k) :
    (k:ℤ)^2-1 ≤
      2*(∑ i ∈ range k, ∑ j ∈ range k, gap (f (i*(k+1))) (f (j*(k+1)))) := by
  have he (i j : ℕ) :
      2*gap (f (i*(k+1))) (f (j*(k+1))) = 1-f (i*(k+1))*f (j*(k+1)) :=
    gap_id (safe.sign _) (safe.sign _)
  have he1 : 0+(k-1)*(k+1)<k^2 := by have := width_square hk; omega
  have hh := Period.ap_sq_le_one (safe.small 0 (k+1) (by omega) he1)
  simp only [ap,zero_add,sq] at hh
  simp only [mul_sum,he,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  simp only [← mul_sum,← sum_mul]
  linarith

lemma total_cover (safe : Safe (k^2) k f) (hk : 5 ≤ k) (ho : k%2=1)
    (w : ZMod (k+1) → ℤ) :
    (k:ℤ)^2-1 ≤ 4*(∑ i ∈ range k, ∑ j ∈ range k, cover k w f i j) := by
  have hh := sum_le_sum (s:=range k) (fun i hi => sum_le_sum (s:=range k) (fun j hj =>
    paired_cover safe hk ho w i j (mem_range.mp hi) (mem_range.mp hj)))
  simp only [sum_add_distrib] at hh
  conv at hh => rhs; rhs; rw [sum_comm]
  linarith only [hh,main_bound safe (by omega)]

theorem no_large (safe : Safe (k^2) k f) (hk : 1000000 ≤ k) (ho : k%2=1) : False := by
  let h := (k+1)/2
  have hp : k+1=2*h := by unfold h; omega
  let w := model k h f
  have hg : binary (maincol k f) := fun i => safe.sign _
  have hx := hit_limit hp (model_binary k h f) (model_anti hp f) hg k (by omega)
  have hb := bad_limit w f (show 5 ≤ k by omega)
  have hu := model_limit safe hk ho hp
  have hm := sum_margin (show 3 ≤ k by omega)
  have he := total_cover safe (by omega) ho w
  simp only [cover,sum_add_distrib] at he
  rw [Nat.cast_add,Nat.cast_one] at hx
  have hlarge : (1000000:ℤ) ≤ k := by omega
  unfold w at he hb
  linarith only [hx,hb,hu,hm,he,hlarge,mul_le_mul_of_nonneg_right hlarge
    (Nat.cast_nonneg (α:=ℤ) k)]

end Erdos176.Cycle
