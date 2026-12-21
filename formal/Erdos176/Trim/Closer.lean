import Erdos176.Trim.Completion

/-!
For the first test, the late site is within k positions of p*i.
The early site is a convex combination of p*i and p*v. Thus a single
extra row at each end is enough once the first two strips are past.
-/
namespace Erdos176.Trim
open Finset Four Stability Cycle Grid Cap Center Interior
variable {k h i j v : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
set_option maxHeartbeats 850000

variable {d : ZMod (k+1)}

lemma between_rows (hi : fringe k (j-2) i=0) :
    j+1 ≤ i ∧ i ≤ k-j-2 := by
  have := middle hi
  omega

lemma sites (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (S : Finset (ZMod (k+1)))
    (hi : fringe k (j-2) i=0) (hv : fringe k (j-2) v=0) :
    role k w (mask k j w f) S 1 (fun _ => true) i v +
      role k w (mask k j w f) S 2 (fun _ => false) i v =
    role k w f S 1 (fun _ => true) i v + role k w f S 2 (fun _ => false) i v := by
  have hl := middle hi
  have hu := middle hv
  have hp := between_rows (j:=j) hi
  have hq := between_rows (j:=j) hv
  have h1 : pos k i v (place k 1 true) = ((k:ℤ)+1)*i+((i:ℤ)-v) := by
    unfold pos place
    simp
    ring
  have h2 : pos k i v (place k 2 false) = ((k:ℤ)+1)*v+2*((i:ℤ)-v) := by
    simp [pos,place]
  have ha (r : ℕ) (hr : j+1 ≤ r) (hr' : r ≤ k-j-2) :
      0 ≤ ((k:ℤ)+1)*(r-j-1) ∧ 0 ≤ ((k:ℤ)+1)*(k-j-2-r) :=
    ⟨mul_nonneg (by omega) (by omega),mul_nonneg (by omega) (by omega)⟩
  have hb (z : ℤ) (hz : (j:ℤ)*(k+1) ≤ z) (hz' : z < (k-1-j:ℤ)*(k+1)) :
      mask k j w f z.toNat = f z.toNat := by
    have hh : (((k-1-j)*(k+1):ℕ):ℤ)=(k-1-j:ℤ)*(k+1) := by
      rw [Nat.cast_mul,Nat.cast_sub (by omega : j ≤ k-1),Nat.cast_sub (by omega : 1 ≤ k)]
      push_cast; rfl
    have ht : ((j*(k+1):ℕ):ℤ)=(j:ℤ)*(k+1) := by push_cast; rfl
    rw [mask,if_pos (by omega)]
  have he := ha i hp.1 hp.2
  have hd : -(k:ℤ) ≤ (i:ℤ)-v ∧ (i:ℤ)-v ≤ k := by omega
  have hz : (j:ℤ)+1 ≤ i ∧ (i:ℤ) ≤ k-j-2 := by omega
  have h3 := hb (((k:ℤ)+1)*i+((i:ℤ)-v)) (by linarith) (by linarith)
  have he1 := mul_nonneg (show (0:ℤ) ≤ k-1 by omega) (show (0:ℤ) ≤ v-j-1 by omega)
  have he2 := mul_nonneg (show (0:ℤ) ≤ k-1 by omega) (show (0:ℤ) ≤ k-j-2-v by omega)
  have h4 := hb (((k:ℤ)+1)*v+2*((i:ℤ)-v)) (by linarith) (by linarith)
  simp only [role,Cycle.cost,discrepancy,h1,h2,h3,h4]

lemma trimmed_pay (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hd : d ∈ initial w)
    (hi : i<k) (hv : v<k) (j : ℕ) :
    4*failed w (maincol k f) {d} i v ≤
      4*(role k w (mask k j w f) {d} 1 (fun _ => true) i v +
         role k w (mask k j w f) {d} 2 (fun _ => false) i v) +
      toll k f d i v + 4*edges k (j-2) w f d i v := by
  by_cases h : fringe k (j-2) i=0 ∧ fringe k (j-2) v=0
  · rw [sites _ _ _ h.1 h.2]
    have hm := middle h.1
    have hm' : margin k i=0 := by unfold margin; split_ifs <;> omega
    have he := fee_one safe hk hd i v hi hv
    have hh : fee k f d i v=toll k f d i v := by simp [fee,toll,hm']
    rw [hh] at he
    linarith only [he,edges_nonneg k (j-2) w f d i v]
  have he := pay_edge w f d (i:=i) (v:=v) (j:=j-2) (by
    have := fringe_nonneg k (j-2) i
    have := fringe_nonneg k (j-2) v
    omega)
  have hl := role_nonneg w (mask k j w f) {d} 1 (fun _ => true) i v
  have hr := role_nonneg w (mask k j w f) {d} 2 (fun _ => false) i v
  linarith only [he,hl,hr,toll_nonneg safe (by omega) d hi hv]

lemma trimmed_count (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hj : j+3 ≤ k)
    (hd : d ∈ initial w) :
    4*countStep k w f d ≤
    4*(misses k w (mask k j w f) d.val + misses k w (mask k j w f) (step2 d).val) +
    tolls k f d + 8*(((j-2:ℕ):ℤ)+3) := by
  let g := mask k j w f
  have hh := sum_le_sum (s:=range k) (fun i hi => sum_le_sum (s:=range k) (fun v hv =>
    trimmed_pay safe hk hd (mem_range.mp hi) (mem_range.mp hv) j))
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
  linarith only [hh,h1,h2,edge_total (show j-2+3 ≤ k by omega) w f d]

end Erdos176.Trim
