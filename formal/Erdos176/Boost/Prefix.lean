import Erdos176.Kernel
import Mathlib.Tactic.Positivity

/-! Covering a short arithmetic progression by intervals from the pair kernels.
The normalized variables in the paper have been cleared of denominators. -/
namespace Erdos176.Boost
open Finset

def coef (q r i : ℕ) : ℤ := (q:ℤ)*r+2*i*((q:ℤ)-r-i)

lemma prefix_sum (q r l : ℕ) :
    3*(∑ i ∈ range (l+1), coef q r i) =
    (l+1:ℤ)*(3*q*r+3*((q:ℤ)-r)*l-2*(l:ℤ)^2-l) := by
  induction l with
  | zero => simp [coef,mul_assoc]
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih]
    simp only [coef,Nat.cast_succ]
    ring

lemma major (q r l : ℕ) (hr : 0 < r) (hl : l+r ≤ q) :
    ((l:ℤ)*(3*q*r+3*((q:ℤ)-r)*l-2*(l:ℤ)^2)) ≤
    3*(∑ i ∈ range (l+1), coef q r i) := by
  rw [prefix_sum]
  have h1 := mul_nonneg (Int.natCast_nonneg l) (show (0:ℤ) ≤ (q:ℤ)-r-l by omega)
  have h2 := mul_nonneg (Int.natCast_nonneg q) (show (0:ℤ) ≤ (r:ℤ)-1 by omega)
  linarith only [h1,h2,show (l:ℤ) ≤ q by omega,Int.natCast_nonneg q]

lemma left_small (q d B h l u v : ℤ)
    (_hq : 0 ≤ q) (_hd : 0 ≤ d) (hb : 0 < B) (hh : 0 < h) (_hl : 0 ≤ l)
    (hu : 0 ≤ u) (hv : v ≤ B)
    (ht : 5*q^2 ≤ 3*B) (he : h*(10*u+3*d^2) ≤ 10*q*d*l) :
    4*h^2*u*v ≤ 2*l^2*B^2 := by
  have h1 : 2*h^2*u ≤ l^2*B := by
    linarith only [mul_le_mul_of_nonneg_left he hh.le, sq_nonneg (5*q*l-3*h*d),
      mul_le_mul_of_nonneg_right ht (sq_nonneg l)]
  linarith only [mul_le_mul_of_nonneg_right h1 hb.le,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ h^2*u by positivity)]

lemma left_large (q d B h l u v : ℤ)
    (_hq : 0 ≤ q) (_hd : 0 ≤ d) (hb : 0 < B) (hh : 0 < h)
    (hl : l ≤ h) (hm : h ≤ 2*l) (hu : 0 ≤ u) (hv : u+v ≤ B)
    (ht : 5*q^2 ≤ 3*B) (hk : 5*q*d ≤ 2*B) (he : h*(10*u+3*d^2) ≤ 10*q*d*l) :
    4*h*u*v ≤ l*B^2 := by
  have h1 : 0 ≤ (10*l-2*h)*B-5*h*q*d := by
    linarith only [mul_le_mul_of_nonneg_left hk hh.le,
      mul_nonneg (show 0 ≤ 10*l-4*h by omega) hb.le]
  have h2 : 25*h*u ≤ (10*l-2*h)*B := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*B by omega)
    linarith only [mul_le_mul_of_nonneg_right he hb.le,
      mul_le_mul_of_nonneg_right ht (show 0 ≤ h*d^2 by positivity),
      mul_nonneg (sub_nonneg.mpr hk) h1]
  have h3 : 0 ≤ 25*h*B-(10*l-2*h)*B-25*h*u := by
    linarith only [h2,mul_nonneg (show 0 ≤ 29*h-20*l by omega) hb.le]
  have h4 : 0 ≤ 400*l^2-535*l*h+216*h^2 := by
    linarith only [sq_nonneg (20*l-13*h),mul_nonneg hh.le (sub_nonneg.mpr hl),sq_nonneg h]
  apply le_of_mul_le_mul_left _ (show 0 < 625*h by omega)
  linarith only [mul_nonneg (sub_nonneg.mpr h2) h3,mul_nonneg h4 (sq_nonneg B),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ h^2*u by positivity)]

lemma cover_algebra (q r d B h l u v s : ℤ)
    (hq : 0 ≤ q) (hr : 0 < r) (hd : 0 ≤ d) (hb : 0 < B)
    (hh : 0 < h) (eh : h+r=q) (hl : 0 ≤ l) (hl' : l ≤ h)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v ≤ B)
    (ht : 5*q^2 ≤ 3*B) (hk : 5*q*d ≤ 2*B)
    (he : l=h ∨ h*(10*u+3*d^2) ≤ 10*q*d*l)
    (hs : l*(3*q*r+3*h*l-2*l^2) ≤ 3*s) :
    4*q^2*h*u*v ≤ 3*B^2*s := by
  have h0 : q^2 ≤ 3*q*r+h^2 := by
    subst q
    nlinarith
  by_cases hm : h ≤ 2*l
  · have h1 : q^2*l ≤ 3*s := by
      linarith only [hs,mul_le_mul_of_nonneg_right h0 hl,
        mul_nonneg hl (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hl'))]
    have h2 : 4*h*u*v ≤ l*B^2 := by
      rcases he with he|he
      · rw [he]
        have h3 : 4*u*v ≤ B^2 := by nlinarith [sq_nonneg (u-v)]
        linarith only [mul_le_mul_of_nonneg_left h3 hh.le]
      · exact left_large q d B h l u v hq hd hb hh hl' hm hu huv ht hk he
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg B),
      mul_le_mul_of_nonneg_left h2 (sq_nonneg q)]
  · have h1 : 2*q^2*l^2 ≤ 3*h*s := by
      have h3 : 0 ≤ 3*q*r+l*h := by positivity
      linarith only [mul_le_mul_of_nonneg_left hs hh.le,
        mul_le_mul_of_nonneg_right h0 (sq_nonneg l),
        mul_nonneg (mul_nonneg (show 0 ≤ h-2*l by omega) hl) h3]
    have h2 := left_small q d B h l u v hq hd hb hh hl hu (by omega) ht (he.resolve_left (by omega))
    apply le_of_mul_le_mul_left _ hh
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg B),
      mul_le_mul_of_nonneg_left h2 (sq_nonneg q)]

end Erdos176.Boost
