import Erdos176.Trim.Sector

/-! Initial shifts and odd shifts failing one of the first two tests. -/
namespace Erdos176.Trim
open Finset Four Stability Cycle Grid Cap Center Interior
variable {k h i j v : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
set_option maxHeartbeats 850000

lemma raw_cost (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hj : j+3 ≤ k) :
    amount (maincol k f) (initial (model k h f)) ≤
      2*(∑ d ∈ initial (model k h f), errors k h j f d) +
      2*(∑ d ∈ doubles (model k h f), errors k h j f d) +
      (2*width j+3)*((k:ℤ)+1) := by
  let u := model k h f
  let m := errors k h j f
  have hw : binary u := model_binary k h f
  have ha : anti u h := model_anti hp f
  have he (d : ZMod (k+1)) (hd : d ∈ initial u) :
      2*delta (maincol k f) d ≤ 4*m d + 4*m (step2 d) + tolls k f d + (8*width j+4) := by
    have hc := trimmed_count safe hk hj hd
    have hx := first_omitted safe hw d
    dsimp only [m,errors,u,width] at *
    omega
  have hh := sum_le_sum he
  have hc : (initial u).card = h := count_initial hp hw ha
  have hp' : (k:ℤ)+1 = 2*h := by omega
  have hp'' := congrArg (fun x : ℤ => (4*width j+2)*x) hp'
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,hc] at hh
  change amount _ (initial u) ≤ 2*(∑ d ∈ initial u, m d)+2*(∑ d ∈ doubles u, m d)+_
  rw [amount,doubles,sum_image (inj_initial hp hw ha)]
  linarith only [hh,hp'',tolls_total safe (by omega) (initial u)]

lemma primary_width (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1) :
    ((k:ℤ)-4*j-3)*amount (maincol k f) (initial (model k h f)) ≤
      variance k j f + (2*width j+3)*((k:ℤ)+1)*((k:ℤ)-4*j-3) := by
  let u := model k h f
  have hw : binary u := model_binary k h f
  have ha : anti u h := model_anti hp f
  have hs : separate (doubles u) h := by
    unfold doubles
    rw [← times_two]
    exact even_sep hp hh _ 2 (Or.inl rfl)
  have he := sector safe (by omega) hp hj hs (count_doubles hp hw ha)
  have hi := sector safe (by omega) hp hj (initial_sep hp hw ha) (count_initial hp hw ha)
  have hx := mul_le_mul_of_nonneg_left (raw_cost safe hk hp (show j+3 ≤ k by omega))
    (show (0:ℤ) ≤ k-4*j-3 by omega)
  dsimp only [u] at he hi
  linarith only [he,hi,hx]

lemma primary (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1) :
    ((k:ℤ)-4*j-3)*amount (maincol k f) (initial (model k h f)) ≤
      variance k j f + (2*(j:ℤ)+9)*((k:ℤ)+1)*((k:ℤ)-4*j-3) := by
  have hu : 2*width j+3 ≤ 2*(j:ℤ)+9 := by unfold width;omega
  have hp' : (0:ℤ) ≤ k+1 := by omega
  have hr : (0:ℤ) ≤ k-4*j-3 := by omega
  exact (primary_width safe hk hp hh hj).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hp') hr) _)

lemma secondary (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1) (hc : Nat.Coprime 3 (k+1)) :
    ((k:ℤ)-4*j-3)*amount (maincol k f) (oddFail (model k h f)) ≤
      2*variance k j f + (8*(j:ℤ)+22)*((k:ℤ)+1)*((k:ℤ)-4*j-3) := by
  have ht := odd_limit safe hk hp (model_binary k h f) (model_anti hp f) hh hc
  have hs := sum_le_sum (s:=range (k+1))
    (fun _ hb => strip_distance safe (by omega) hp hj (mem_range.mp hb))
  rw [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← distance_split] at hs
  push_cast at hs
  unfold variance
  have hl : (0:ℤ) ≤ k-4*j-3 := by omega
  linarith only [hs,mul_le_mul_of_nonneg_left ht hl,hl]

end Erdos176.Trim
