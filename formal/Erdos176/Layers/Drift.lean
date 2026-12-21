import Erdos176.Layers.Coefficients

/-! Keep the separate contributions of both sites when moving a window. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def sampled (k j : ℕ) (f : ℕ → ℤ) (x t : ℤ) :=
  contrast k j f x * ∑ d ∈ used k x, atIdx f (x+t*d)

def incoming (k j i : ℕ) (f : ℕ → ℤ) (x : ℤ) :=
  2*magnitude k j f x+sampled k j f x ((i:ℤ)-j)

def outgoing (k j i : ℕ) (f : ℕ → ℤ) (x : ℤ) :=
  -sampled k j f x ((k:ℤ)+1+i-j)

lemma sampled_bounds (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hx : core k j x) (hj : j≤k) {t : ℤ} (hs : -(j:ℤ) ≤ t) (ht : t≤k) (hne : t ≠ 0) :
    -(2*magnitude k j f x) ≤ sampled k j f x t ∧ sampled k j f x t ≤ 0 := by
  have he := abs_le.mp (row_balance safe hk hx hj hs ht hne)
  have he' : -2 ≤ atIdx f x * (∑ d ∈ used k x, atIdx f (x+t*d)) ∧
      atIdx f x * (∑ d ∈ used k x, atIdx f (x+t*d)) ≤ 0 := by
    rw [sum_used hk (core_in hx)]
    simp only [mul_zero,add_zero]
    rcases at_sign safe.sign x with h|h <;> rw [h] <;> constructor <;> linarith only [he.1,he.2]
  have hm := magnitude_nonneg safe.sign k j x
  unfold sampled
  rw [contrast_eq safe.sign]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right he'.1 hm,
    mul_le_mul_of_nonneg_right he'.2 hm]

lemma incoming_pos (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hx : core k j x) (hj : j ≤ k)
    (hi : i < j) : 0 ≤ incoming k j i f x := by
  unfold incoming
  have he := (sampled_bounds safe hk hx hj (t := (i:ℤ)-j) (by omega) (by omega) (by omega)).1
  omega

lemma outgoing_pos (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hx : core k j x) (hj : j ≤ k)
    (hi : i < j) : 0 ≤ outgoing k j i f x :=
  neg_nonneg.mpr (sampled_bounds safe hk hx hj (t := (k:ℤ)+1+i-j)
    (by omega) (by omega) (by omega)).2

lemma one_move (f : ℕ → ℤ) (k : ℕ) (hi : i < j) (x : ℤ) :
    contrast k j f x*(readings k (j-i) f x-readings k (j-(i+1)) f x) =
      incoming k j i f x+outgoing k j i f x-2*magnitude k j f x := by
  have he (d : ℤ) :
      window k f (x-((j-i:ℕ):ℤ)*d) d-window k f (x-((j-(i+1):ℕ):ℤ)*d) d =
        atIdx f (x+((i:ℤ)-j)*d)-atIdx f (x+((k:ℤ)+1+i-j)*d) := by
    have hh := window_move k f (x-((j-i:ℕ):ℤ)*d) d
    rw [show x-((j-i:ℕ):ℤ)*d+d=x-((j-(i+1):ℕ):ℤ)*d by
      rw [Nat.cast_sub hi.le,Nat.cast_sub hi];push_cast;ring,
      show x-((j-i:ℕ):ℤ)*d+((k:ℤ)+1)*d=x+((k:ℤ)+1+i-j)*d by rw [Nat.cast_sub hi.le];ring,
      show x-((j-i:ℕ):ℤ)*d=x+((i:ℤ)-j)*d by rw [Nat.cast_sub hi.le];ring] at hh
    rw [show x-((j-i:ℕ):ℤ)*d=x+((i:ℤ)-j)*d by rw [Nat.cast_sub hi.le];ring]
    linarith only [hh]
  rw [readings,readings,← sum_sub_distrib]
  simp only [he,sum_sub_distrib,incoming,outgoing,sampled]
  ring

lemma movement (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hx : core k j x) (hj : j ≤ k)
    (hj' : 0 < j) :
    magnitude k j f x*Center.count k f x - 2*(j:ℤ)*magnitude k j f x +
      (∑ i ∈ range j, incoming k j i f x)+outgoing k j 0 f x ≤
        contrast k j f x*readings k j f x := by
  have h (n : ℕ) (hn : n≤j) :
      contrast k j f x*(readings k j f x-readings k (j-n) f x) =
        (∑ i ∈ range n, (incoming k j i f x+outgoing k j i f x))-2*(n:ℤ)*magnitude k j f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,Nat.cast_succ]
      linarith only [ih (by omega),one_move f k hn x]
  have he := h j le_rfl
  rw [Nat.sub_self,sum_add_distrib] at he
  have hu := single_le_sum (s:=range j) (fun _ hi =>
    outgoing_pos safe hk hx hj (mem_range.mp hi)) (mem_range.mpr hj')
  rw [count_eq hk (core_in hx)]
  rw [contrast_eq safe.sign] at he ⊢
  linarith only [he,hu]

end Erdos176.Layers
