import Erdos176.Smooth.Error
import Erdos176.Smooth.Mass

/-! The missing position and the missing step have the same residue. Charge both with a single square. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {G : Circle k → Circle k → ℤ}

lemma odd_total (G : Circle k → Circle k → ℤ) (hg : ∀ b d, G b (-d) = -G b d)
    (b : Circle k) : ∑ d, G b d = 0 := by
  have he : (∑ d, G b (-d)) = ∑ d, G b d :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (by intro a;rfl)
  simp only [hg,sum_neg_distrib] at he
  omega

lemma raw_term (hk : 1 ≤ k) (f : ℕ → ℤ) (hg : ∀ b d, G b (-d) = -G b d)
    (hz : ∀ b, G b 0 = 0) :
    (∑ P ∈ field k, atIdx f P.1*lift G P) =
    ∑ x ∈ square k, -(atIdx f x*G x (missing k x)) := by
  rw [sites k _ hk]
  refine sum_congr rfl fun x hx => ?_
  have hi : inside k x := mem_Ico.mp hx
  simp only [lift,← mul_sum,complete hk hi (G x),odd_total G hg,hz,sub_zero,zero_sub,mul_neg]


def square_cost (q t : ℤ) := (q+|t|)^2

lemma charge (C D q a b : ℤ) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    2*C*D*(a*b+q*|b|) ≤ C^2*square_cost q a + D^2*b^2 := by
  have hh := mul_le_mul_of_nonneg_left (le_abs_self (a*b)) (show 0 ≤ 2*C*D by positivity)
  rw [abs_mul] at hh
  have he := sq_nonneg (C*(q+|a|)-D*|b|)
  unfold square_cost
  linarith only [hh,he,congrArg (fun z : ℤ => D^2*z) (sq_abs b)]

lemma charge_aux (hk : 1 ≤ k) (f : ℕ → ℤ)
    {C D : ℤ} (hc : 0 ≤ C) (hd : 0 ≤ D) (x : ℤ) (b : ℤ) :
    2*C*D*(((k:ℤ)-1)*(-(atIdx f x*b)+|b|)+V k f x*b) ≤
      C^2*square_cost ((k:ℤ)-1) (contrast k 0 f x)+D^2*b^2 := by
  have he := charge C D ((k:ℤ)-1) (-(contrast k 0 f x)) b hc hd
  rw [show square_cost ((k:ℤ)-1) (-(contrast k 0 f x)) =
    square_cost ((k:ℤ)-1) (contrast k 0 f x) by simp [square_cost]] at he
  rw [diff_eq hk] at he ⊢
  linarith only [he]

lemma row_charge (hs : Period.Signs f) (hk : 1 ≤ k)
    (ho : ∀ d, (∑ b, V k f b*G b d)=0) (c : ℕ) {C D : ℤ} (hc : 0 ≤ C) (hd : 0 ≤ D) :
    2*C*D*((k:ℤ)-1)*((∑ t ∈ range k, -(atIdx f (site k c t)*G (site k c t) (missing k (site k c t))))+
      ∑ b, |G b (k-c)|) ≤
      C^2*(∑ t ∈ range k, square_cost ((k:ℤ)-1) (contrast k 0 f (site k c t)))+
      4*C^2*((k:ℤ)-1)^2 + D^2*(∑ b, G b (k-c)^2) := by
  let d : Circle k := (k:Circle k)-c
  have hh (t : ℕ) (ht : t ∈ range k) :
      2*C*D*(((k:ℤ)-1)*(-(atIdx f (site k c t)*G (site k c t) (missing k (site k c t)))+
        |G (site k c t) d|)+V k f (site k c t)*G (site k c t) d) ≤
        C^2*square_cost ((k:ℤ)-1) (contrast k 0 f (site k c t))+D^2*(G (site k c t) d)^2 := by
    rw [missing,site_div c (mem_range.mp ht),Int.cast_natCast]
    exact charge_aux hk f hc hd _ _
  have he := sum_le_sum hh
  simp only [sum_add_distrib,← mul_sum] at he
  rw [row_count k c (fun b => G b d ^ 2),row_count k c (fun b => |G b d|),
    row_count k c (fun b => V k f b*G b d),ho d] at he
  have hu := charge C D ((k:ℤ)-1) (V k f d) (G d d) hc hd
  have hv : square_cost ((k:ℤ)-1) (V k f d) ≤ 4*((k:ℤ)-1)^2 := by
    unfold square_cost
    have hh := pow_le_pow_left₀ (show (0:ℤ) ≤ k-1+|V k f d| by have := abs_nonneg (V k f d);omega)
      (show (k:ℤ)-1+|V k f d| ≤ 2*((k:ℤ)-1) by linarith only [V_bound hs hk d]) 2
    linarith only [hh]
  unfold d at he hu hv
  linarith only [he,hu,mul_le_mul_of_nonneg_left hv (sq_nonneg C)]

lemma error_charge (hs : Period.Signs f) (hk : 1 ≤ k) :
    (∑ x ∈ square k, square_cost ((k:ℤ)-1) (contrast k 0 f x)) ≤
      ((k:ℤ)^2+8)*((k:ℤ)-1)^2+3*((k:ℤ)-1)*variance k 0 f := by
  let q := (k:ℤ)-1
  have hu : (height k 0:ℤ)=q := by unfold height q;omega
  have hh (b : ℕ) (hb : b ∈ range (k+1)) :
      (∑ t ∈ range (height k 0), square_cost q (contrast k 0 f (Center.cell k 0 b t))) =
      q^3+3*q*spread k 0 f b := by
    have he (z : ℤ) : square_cost q z=q^2+2*q*|z|+z^2 := by
      unfold square_cost
      rw [add_sq,sq_abs]
    simp only [he,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum,
      contrast_abs hs,mag_sum 0 f (mem_range.mp hb),contrast_sq hs 0 (mem_range.mp hb),hu]
    ring
  have hl := magnitude_bound hs k 0 (edge k)
  rw [hu] at hl
  have ha := pow_le_pow_left₀ (show 0 ≤ q+|contrast k 0 f (edge k)| by
    have := abs_nonneg (contrast k 0 f (edge k));unfold q;omega)
    (show q+|contrast k 0 f (edge k)| ≤ 3*q by omega) 2
  rw [sum_sites hk,sum_congr rfl hh,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  push_cast
  unfold square_cost variance
  dsimp only [q] at ha ⊢
  linarith only [ha]

def total_abs (G : Circle k → Circle k → ℤ) := ∑ d, ∑ b, |G b d|

theorem row_term (hs : Period.Signs f) (hk : 1 ≤ k) {C D : ℤ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hg : ∀ b d, G b (-d) = -G b d) (hz : ∀ b, G b 0 = 0)
    (ho : ∀ d, (∑ b, V k f b*G b d)=0) :
    2*C*D*((k:ℤ)-1)*((∑ P ∈ field k, atIdx f P.1*lift G P)+total_abs G) ≤
      C^2*(((k:ℤ)^2+4*k+8)*((k:ℤ)-1)^2+3*((k:ℤ)-1)*variance k 0 f)+D^2*bil G G := by
  have he := sum_le_sum (s:=range k) (fun c _ => row_charge hs hk ho c hc hd)
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_range] at he
  rw [← rows hk (fun x => square_cost ((k:ℤ)-1) (contrast k 0 f x)),
    skip_zero (fun d => ∑ b, |G b d|),skip_zero (fun d => ∑ b, G b d ^ 2)] at he
  rw [raw_term hk f hg hz,rows hk]
  simp only [hz,abs_zero,sq,zero_mul,sum_const_zero] at he
  have hu := mul_le_mul_of_nonneg_left (error_charge hs hk) (sq_nonneg C)
  unfold total_abs bil
  simp only [sq] at hu ⊢
  linarith only [he,hu]

end Erdos176.Smooth
