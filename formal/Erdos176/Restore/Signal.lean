import Erdos176.Restore.Weighted

/-! Complete a square using the width of the full column. -/
namespace Erdos176.Restore
open Finset Four Stability Cycle Center
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

lemma weight_bound (k j V H U A w : ℤ)
    (hs : |V| ≤ k-1-2*j) (hd : |H-V| ≤ 2*j)
    (ha : (k-1)^2-H^2-4*j*(k-1) ≤ 2*U)
    (hu : (k-1-2*j-|V|)*U+(k-1-2*j-|V|)*(V*H-2*|V|) ≤ A)
    (hw : (8*(k+1)+w)^2 ≤ 128*((k+1)*(k-1)-4*j*k)) :
    (w+16*j)*((k-1-2*j)^2-V^2) ≤ 8*A := by
  have hn := sub_nonneg.mpr hs
  have ha' := mul_le_mul_of_nonneg_left ha hn
  have hd' := mul_self_le_mul_self (abs_nonneg _) hd
  rw [← sq, sq_abs] at hd'
  have hc := mul_le_mul_of_nonneg_left hd' hn
  have he := mul_nonneg hn (sub_nonneg.mpr hw)
  have hz := mul_nonneg hn (sq_nonneg (8*(k-1-2*j+|V|-(k+1))-w))
  have hv := congrArg (fun x => (k-1-2*j-|V|)*x) (sq_abs V)
  dsimp only at hv
  rw [← sq_abs V]
  linarith only [hu,ha',hc,he,hz,hv]

variable {w : ℤ}

lemma col_floor (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 2*j<k) (hb : b<k+1)
    (hw : (8*((k:ℤ)+1)+w)^2 ≤ 128*(((k:ℤ)+1)*(k-1)-4*j*k)) :
    w*spread k j f b ≤ 8*∑ r ∈ range (height k j),
      contrast k j f (Center.cell k j b r)*readings k j f (Center.cell k j b r) := by
  have h1 := restore_sum safe hk hj hb
  have h2 := weight_sum safe hk j hb
  have h3 := column_bound safe.sign k j b
  simp only [spread,height_int (by omega : 2*0<k),height_int hj,Nat.cast_zero,mul_zero,
    sub_zero] at h1 h2 h3
  have he := weight_bound _ _ _ _ _ _ _ h3 (Smooth.move_column safe.sign hj b) h1 h2 hw
  rw [← height_int hj] at he
  change (w+16*j)*spread k j f b ≤ _ at he
  have hh := sum_le_sum (s:=range (height k j)) (fun _ hr =>
    read_floor safe hk (cell_core hb (mem_range.mp hr)) (by omega : j≤k))
  rw [sum_sub_distrib,← mul_sum,mag_sum j f hb] at hh
  linarith only [he,hh]

lemma test_floor (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 2*j<k)
    (hw : (8*((k:ℤ)+1)+w)^2 ≤ 128*(((k:ℤ)+1)*(k-1)-4*j*k)) :
    w*variance k j f ≤ 8*∑ P ∈ field k, test k j f P*zsum k f P := by
  rw [sum_lift hk (by omega : j≤k)]
  have hh := sum_le_sum (s:=range (k+1)) (fun _ hb =>
    col_floor safe hk hj (mem_range.mp hb) hw)
  simp only [← mul_sum,readings] at hh
  simpa only [variance,← mul_sum,ray,zsum] using hh

end Erdos176.Restore
