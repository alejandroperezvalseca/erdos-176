import Erdos176.Distinguished.Light
import Erdos176.Coupling.Cutoff

/-! Bound the bias of the prescribed signs by the even columns of the original square. -/
namespace Erdos176.Bias
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000
open Truncation
open Distinguished

def tiltMass (w : ZMod (k+1) → ℤ) := |∑ d ∈ initial w, w d|

lemma same (hp : k+1=2*h) (hw : binary w) (ha : anti w h) :
    tiltMass w = |∑ d ∈ doubles w, w d| := by
  have hx : (∑ d ∈ initial w, w d) = -∑ d ∈ doubles w, w d := by
    rw [doubles,sum_image (inj_initial hp hw ha),← sum_neg_distrib]
    apply sum_congr rfl
    intro d hd
    have hn : w d ≠ w (step2 d) := (mem_filter.mp hd).2
    rcases hw d with hv|hv <;> rcases hw (step2 d) with hu|hu <;> omega
  rw [tiltMass,hx,abs_neg]

lemma even_full (safe : Safe (k^2) k f) (hk : 2≤k) (hp : k+1=2*h)
    (hw : binary w) (ha : anti w h) :
    |∑ d ∈ doubles w, Smooth.V k f d| ≤ (k:ℤ)+1 := by
  have hn : ((2:ℕ):ZMod (k+1)) ≠ 0 := by
    intro he
    have hu := val_cast (p:=k+1) 2 (by omega)
    rw [he,ZMod.val_zero] at hu
    omega
  have ht := Smooth.full_bound safe hk hn 0
  have he := half_split hp (initial_sep hp hw ha) (count_initial hp hw ha)
    (fun d => Smooth.V k f (step2 d))
  have hs (d : ZMod (k+1)) : step2 (d+(h:ZMod (k+1))) = step2 d := by
    rw [step2,step2,add_add_add_comm,double_h h hp,add_zero]
  simp_rw [hs] at he
  rw [Smooth.full] at ht
  simp only [zero_add,Nat.cast_ofNat,two_mul] at ht
  change |∑ d, Smooth.V k f (step2 d)| ≤ ((k:ℤ)+1)+((k:ℤ)+1) at ht
  rw [← he] at ht
  rw [doubles,sum_image (inj_initial hp hw ha)]
  rw [abs_le] at ht ⊢
  omega

lemma item (hs : Period.Signs f) (hj : 2*j<k) (h : ℕ) (d : ZMod (k+1)) :
    |((k:ℤ)-1-2*j)*model k h f d - Smooth.V k f d| ≤
      2*errors k h j f d+2*j := by
  let u := model k h f
  have hw : binary u := model_binary k h f
  have he : 2*errors k h j f d = (height k j:ℤ)-u d.val*column k j f d.val :=
    misses_in hw hs hj (ZMod.val_lt d)
  rw [height_int hj,ZMod.natCast_zmod_val] at he
  have hx := abs_le.mp (Smooth.move_column hs hj d.val)
  have hc := column_bound hs k j d.val
  rw [abs_le,height_int hj] at hc
  change |((k:ℤ)-1-2*j)*u d-column k 0 f d.val| ≤ _
  rw [abs_le]
  rcases hw d with h|h <;> rw [h] at he ⊢ <;> constructor <;> linarith only [he,hx,hc]

lemma biased (safe : Safe (k^2) k f) (hk : 2≤k) (hp : k+1=2*h)
    (hh : h%2=1) (hj : 4*(2*j+2) ≤ k+1) :
    2*((k:ℤ)-4*j-3)*((k:ℤ)-1-2*j)*tiltMass (model k h f) ≤
      variance k j f+((k:ℤ)-4*j-3)*((k:ℤ)+1)*(2*j+2) := by
  let u := model k h f
  have hw : binary u := model_binary k h f
  have ha : anti u h := model_anti hp f
  have hn := count_doubles hp hw ha
  have hf := even_full safe hk hp hw ha
  have hs : separate (doubles u) h := by
    unfold doubles
    rw [← times_two]
    exact even_sep hp hh _ 2 (Or.inl rfl)
  have he := sector safe hk hp hj hs hn
  have hu := sum_le_sum (s:=doubles u) (fun d _ =>
    item safe.sign (by omega : 2*j<k) h d)
  have hx := (abs_sum_le_sum_abs _ _).trans hu
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hn] at hx
  have ht : ((k:ℤ)-1-2*j)*tiltMass u ≤
      2*(∑ d ∈ doubles u, errors k h j f d)+(j+1:ℤ)*((k:ℤ)+1) := by
    rw [same hp hw ha,← abs_of_nonneg (by omega : 0 ≤ (k:ℤ)-1-2*j),← abs_mul]
    rw [abs_le] at hf hx ⊢
    have hh' := congrArg (fun z : ℤ => z*j) (show (k:ℤ)+1=2*h by omega)
    dsimp only [u] at *
    constructor <;> linarith only [hf,hx,hh']
  linarith only [mul_le_mul_of_nonneg_left ht (by omega : 0 ≤ (k:ℤ)-4*j-3),he]

#print axioms biased

end Erdos176.Bias
