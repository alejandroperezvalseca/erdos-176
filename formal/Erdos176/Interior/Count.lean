import Erdos176.Interior.Fringe
import Erdos176.Interior.Rates

/-!
Count the two possible errors of the first grid test using only positions
in the strip. Keep the discarded indices separate from the grid exceptions.
-/
namespace Erdos176.Interior
open Finset Four Stability Cycle Grid Cap Center
variable {k h j : ℕ} {f : ℕ → ℤ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 650000

variable {d : ZMod (k+1)} {i v : ℕ}

lemma middle (hz : fringe k j i = 0) : j+3 ≤ i ∧ i < k-(j+3) := by
  unfold fringe at hz
  split_ifs at hz <;> omega

lemma mask_site (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) {r : ℕ} (hr : fringe k j r=0)
    {z : ℤ} (hz : -2*(k:ℤ) ≤ z ∧ z ≤ 2*(k:ℤ)) :
    mask k j w f (((k:ℤ)+1)*r+z).toNat = f (((k:ℤ)+1)*r+z).toNat := by
  obtain ⟨hl,hu⟩ := middle hr
  have ha := mul_nonneg (show (0:ℤ) ≤ (r:ℤ)-j-3 by omega) (show (0:ℤ) ≤ k+1 by omega)
  have hb := mul_nonneg (show (0:ℤ) ≤ (k:ℤ)-j-4-r by omega) (show (0:ℤ) ≤ k+1 by omega)
  have ha' : ((j*(k+1):ℕ):ℤ) ≤ (k+1:ℤ)*r+z := by
    push_cast
    linarith only [ha,hz.1,Nat.cast_nonneg (α:=ℤ) k]
  have hb' : (k+1:ℤ)*r+z < (((k-1-j)*(k+1):ℕ):ℤ) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : j ≤ k-1),Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    linarith only [hb,hz.2,Nat.cast_nonneg (α:=ℤ) k]
  rw [mask,if_pos (by omega)]

lemma roles_equal (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (S : Finset (ZMod (k+1)))
    (hi : fringe k j i=0) (hv : fringe k j v=0) :
    role k w (mask k j w f) S 1 (fun _ => true) i v +
      role k w (mask k j w f) S 2 (fun _ => false) i v =
    role k w f S 1 (fun _ => true) i v + role k w f S 2 (fun _ => false) i v := by
  have hu := middle hi
  have hl := middle hv
  have h1 : pos k i v (place k 1 true) = ((k:ℤ)+1)*i+((i:ℤ)-v) := by
    unfold pos place
    simp
    ring
  have h2 : pos k i v (place k 2 false) = ((k:ℤ)+1)*v+2*((i:ℤ)-v) := by
    simp [pos,place]
  have e1 := mask_site w f hi (z:=(i:ℤ)-v) (by omega)
  have e2 := mask_site w f hv (z:=2*((i:ℤ)-v)) (by omega)
  simp only [role,Cycle.cost,discrepancy,h1,h2,e1,e2]

lemma pay_edge (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (d : ZMod (k+1))
    (he : 1 ≤ fringe k j i + fringe k j v) :
    failed w (maincol k f) {d} i v ≤ edges k j w f d i v := by
  have hu := edges_nonneg k j w f d i v
  by_cases hx : (i:ZMod (k+1))-v=d
  · simp only [failed,mem_singleton,crosses,hx,if_true,direction]
    by_cases ha : maincol k f i=w d
    · rw [if_pos ha]
      by_cases hb : maincol k f v=w d
      · rw [gap,if_pos (ha.trans hb.symm)]
        exact hu
      simp only [edges,Grid.diff,hx,if_true,incoming,outgoing,ha,hb,if_false] at *
      exact le_trans (gap_bounds _ _).2 he
    rw [if_neg ha]
    exact hu
  simp only [failed,mem_singleton,hx,if_false]
  exact hu

lemma pay (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hd : d ∈ initial w)
    (hi : i<k) (hv : v<k) (j : ℕ) :
    4*failed w (maincol k f) {d} i v ≤
      4*(role k w (mask k j w f) {d} 1 (fun _ => true) i v +
         role k w (mask k j w f) {d} 2 (fun _ => false) i v) +
      toll k f d i v + 4*edges k j w f d i v := by
  by_cases h : fringe k j i=0 ∧ fringe k j v=0
  · rw [roles_equal _ _ _ h.1 h.2]
    have hm := middle h.1
    have hm' : margin k i=0 := by unfold margin; split_ifs <;> omega
    have he := fee_one safe hk hd i v hi hv
    have hh : fee k f d i v=toll k f d i v := by simp [fee,toll,hm']
    rw [hh] at he
    linarith only [he,edges_nonneg k j w f d i v]
  have he := pay_edge w f d (i:=i) (v:=v) (j:=j) (by
    have := fringe_nonneg k j i
    have := fringe_nonneg k j v
    omega)
  have hl := role_nonneg w (mask k j w f) {d} 1 (fun _ => true) i v
  have hr := role_nonneg w (mask k j w f) {d} 2 (fun _ => false) i v
  linarith only [he,hl,hr,toll_nonneg safe (by omega) d hi hv]

lemma count (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hj : j+3 ≤ k)
    (hd : d ∈ initial w) :
    4*countStep k w f d ≤
    4*(misses k w (mask k j w f) d.val + misses k w (mask k j w f) (step2 d).val) +
    tolls k f d + 8*((j:ℤ)+3) := by
  let g := mask k j w f
  have hh := sum_le_sum (s:=range k) (fun i hi => sum_le_sum (s:=range k) (fun v hv =>
    pay safe hk hd (mem_range.mp hi) (mem_range.mp hv) j))
  have he (t : ℕ) : Set.InjOn (mult (k+1) t) (↑({d} : Finset (ZMod (k+1)))) := by
    intro x hx y hy _
    simp only [mem_coe,mem_singleton] at hx hy
    exact hx.trans hy.symm
  have h1 := role_limit w g {d} 1 (fun _ => true) hk (by intro;simp [valid]) (he _)
  have h2 := role_limit w g {d} 2 (fun _ => false) hk (by intro;simp [valid]) (he _)
  rw [times_one,image_singleton,id_eq,one_column] at h1
  rw [times_two,image_singleton,one_column] at h2
  simp only [← mul_sum,sum_add_distrib] at hh
  unfold countStep Grid.square tolls
  dsimp only [g] at h1 h2
  linarith only [hh,h1,h2,edge_total hj w f d]

end Erdos176.Interior
