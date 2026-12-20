import Erdos176.Center.Rows

/-! For a fixed central position, the signed sum of windows changes by at most two per slot. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {i j : ℕ} {x d s : ℤ}

lemma at_sign (h : Period.Signs f) (x : ℤ) : sign (atIdx f x) := h _

lemma inside_shift (hk : 1 ≤ k) (hx : core k j x) (hj : j≤k)
    (hd : d ∈ steps k x) (hs : -(j:ℤ) ≤ s) (ht : s≤k) : inside k (x+s*d) := by
  by_cases hn : 0 ≤ s
  · exact between (core_in hx) ((mem_steps hk).mp hd) hn ht
  have hh := nested (i:=(j:ℤ).toNat-(-s).toNat) hk hx hd (by omega) hj
  rw [show (j:ℤ)-↑((j:ℤ).toNat-(-s).toNat) = -s by omega,neg_mul,sub_neg_eq_add] at hh
  exact core_in hh.1

lemma row_balance (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hx : core k j x) (hj : j≤k) (hs : -(j:ℤ) ≤ s) (ht : s≤k) (hne : s ≠ 0) :
    |∑ d ∈ steps k x, atIdx f (x+s*d)| ≤ 1 := by
  have hy (a : ℕ) (ha : a<k) : inside k (x-s*(x/k)+(a:ℤ)*s) := by
    have he : (a:ℤ)-x/k ∈ steps k x := mem_image.mpr ⟨a,mem_range.mpr ha,rfl⟩
    rw [show x-s*(x/k)+(a:ℤ)*s=x+s*(a-x/k) by ring]
    exact inside_shift hk hx hj he hs ht
  have hl := hy 0 hk
  simp only [Nat.cast_zero,zero_mul,add_zero] at hl
  have hu := hy (k-1) (by omega)
  rw [sum_steps]
  have he (a : ℕ) : x+s*(a-x/k)=x-s*(x/k)+a*s := by ring
  simp only [he]
  exact signed_small safe _ _ hne hl.1 hl.2 hu.1 hu.2

def readings (k j : ℕ) (f : ℕ → ℤ) (x : ℤ) :=
  ∑ d ∈ used k x, window k f (x-j*d) d

lemma window_move (k : ℕ) (f : ℕ → ℤ) (x d : ℤ) :
    window k f (x+d) d-window k f x d =
      atIdx f (x+((k:ℤ)+1)*d)-atIdx f x := by
  have h := sum_range_succ' (fun t : ℕ => atIdx f (x+t*d)) (k+1)
  rw [sum_range_succ] at h
  have he (t : ℕ) : x+((t:ℤ)+1)*d=x+d+t*d := by ring
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,add_zero,he] at h
  unfold window
  rw [he k]
  linarith only [h]

lemma readings_step (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hx : core k j x) (hj : j≤k) (hi : i<j) :
    |readings k i f x-readings k (i+1) f x| ≤ 2 := by
  have he (d : ℤ) :
      window k f (x-i*d) d-window k f (x-((i:ℤ)+1)*d) d =
        atIdx f (x+((k:ℤ)-i)*d)-atIdx f (x+(-((i:ℤ)+1))*d) := by
    have hh := window_move k f (x-((i:ℤ)+1)*d) d
    rw [show x-((i:ℤ)+1)*d+d=x-i*d by ring,
      show x-((i:ℤ)+1)*d+((k:ℤ)+1)*d=x+((k:ℤ)-i)*d by ring] at hh
    rwa [neg_mul,← sub_eq_add_neg]
  have hh (t : ℤ) (h1 : -(j:ℤ) ≤ t) (h2 : t≤k) (h3 : t≠0) :=
    abs_le.mp (row_balance safe hk hx hj h1 h2 h3)
  have hu := hh ((k:ℤ)-i) (by omega) (by omega) (by omega)
  have hl := hh (-((i:ℤ)+1)) (by omega) (by omega) (by omega)
  rw [readings,readings,← sum_sub_distrib,sum_used hk (core_in hx)]
  simp only [Nat.cast_add,Nat.cast_one,he,mul_zero,sub_zero,sub_self,sum_sub_distrib]
  rw [abs_le]
  omega

lemma readings_bound (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hx : core k j x) (hj : j≤k) :
    |readings k 0 f x-readings k j f x| ≤ 2*(j:ℤ) := by
  have H (i : ℕ) (hi : i≤j) : |readings k 0 f x-readings k i f x| ≤ 2*(i:ℤ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := readings_step safe hk hx hj (i:=i) (by omega)
      have := ih (by omega)
      rw [abs_le] at h this ⊢
      omega
  exact H j le_rfl

end Erdos176.Center
