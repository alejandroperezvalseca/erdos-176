import Erdos176.Layers.Upper

/-! The endpoints are in the same column modulo k. Sum that column before squaring. -/
namespace Erdos176.Charges
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

def centered (k : ℕ) (f : ℕ → ℤ) (x : ℤ) :=
  if core k 0 x then contrast k 0 f x else 0

def subtotal (k : ℕ) (f : ℕ → ℤ) (t : ℕ) :=
  ∑ c ∈ range k, centered k f (site k c t)

lemma modulus (safe : Safe (k^2) k f) (hk : 2 ≤ k) {t : ℕ} (ht : t<k) :
    |∑ c ∈ range k, contrast k 0 f (site k c t)| ≤ 4*(k:ℤ) := by
  have h1 : 1 ≤ k := by omega
  have hx : core k 0 (t:ℤ) := by
    unfold core
    simp only [Nat.cast_zero,zero_mul,sub_zero]
    constructor
    · positivity
    nlinarith [show (t:ℤ)<k by omega,show 2 ≤ (k:ℤ) by omega]
  have hr := row_balance safe h1 hx (by omega) (s:=(k:ℤ)) (by omega) le_rfl (by omega)
  rw [sum_steps,Int.ediv_eq_zero_of_lt (by omega) (by omega)] at hr
  have ha (c : ℕ) : (t:ℤ)+k*(c-0:ℤ)=site k c t := by unfold site; ring
  simp only [ha] at hr
  have hop : (1:Circle k) ≠ 0 := by
    intro he
    have hu := val_cast (p:=k+1) 1 (by omega)
    rw [Nat.cast_one,he,ZMod.val_zero] at hu
    omega
  have hh := full_bound safe hk hop 0
  simp only [full,one_mul,zero_add] at hh
  have he : (∑ c ∈ range k, V k f (site k c t)) =
      (∑ b, V k f b) - V k f (t-k) := by
    simp only [site_cast]
    have hu := Grid.sum_range_cycle (fun a : Circle k => V k f (t-a))
    rw [sum_range_succ] at hu
    refine eq_sub_of_add_eq (hu.trans ?_)
    exact Fintype.sum_equiv (Equiv.subLeft (t:Circle k)) _ _ (by intro a;rfl)
  simp only [diff_eq h1,sum_sub_distrib,← mul_sum,he]
  have hh' := V_bound safe.sign h1 (t-k)
  rw [abs_le] at hh hh' hr ⊢
  have hq : (0:ℤ) ≤ k-1 := by omega
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hr.1 hq,
    mul_le_mul_of_nonneg_left hr.2 hq,hh.1,hh.2,hh'.1,hh'.2]

lemma subtotal_bound (safe : Safe (k^2) k f) (hk : 2 ≤ k) {t : ℕ} (ht : t<k) :
    |subtotal k f t| ≤ 6*(k:ℤ) := by
  let F (c : ℕ) := |contrast k 0 f (site k c t)-centered k f (site k c t)|
  have hx (c : ℕ) (hc : c ∈ range k) : F c ≤ if c=k-1 then 2*((k:ℤ)-1) else 0 := by
    unfold F centered
    split_ifs with h h' <;> try simp only [sub_self,abs_zero,sub_zero]
    · omega
    · exact le_rfl
    · have he := magnitude_bound safe.sign k 0 (site k c t)
      unfold height at he
      omega
    have hm : site k c t ∈ (Smooth.square k).filter (fun x => ¬core k 0 x) :=
      mem_filter.mpr ⟨mem_Ico.mpr (site_in (mem_range.mp hc) ht),h⟩
    rw [last_one (by omega : 1≤k),mem_singleton] at hm
    have := mem_range.mp hc
    unfold site Smooth.edge at hm
    exfalso
    nlinarith [mul_nonneg (show (0:ℤ) ≤ k by omega) (show (0:ℤ) ≤ k-2-c by omega)]
  have he := sum_le_sum hx
  rw [sum_ite_eq',if_pos (mem_range.mpr (by omega : k-1<k))] at he
  have hh := (abs_sum_le_sum_abs _ _).trans he
  rw [sum_sub_distrib,abs_le] at hh
  have hb := abs_le.mp (modulus safe hk ht)
  unfold subtotal
  rw [abs_le]
  omega

lemma column_product (hk : 1 ≤ k) (f : ℕ → ℤ) :
    (∑ P ∈ field k, test k 0 f P*test k 0 f (flipped k P)) =
    (∑ t ∈ range k, subtotal k f t ^ 2) -
    ∑ x ∈ Smooth.square k, centered k f x ^ 2 := by
  have he (P : ℤ × ℤ) (hP : P ∈ field k) :
      test k 0 f P*test k 0 f (flipped k P) =
      centered k f P.1*centered k f (P.1+(k:ℤ)*P.2) := by
    rw [base_point hk hP,base_point hk (flipped_in hk hP)]
    rfl
  have hs (c t : ℕ) (hc : c < k) (ht : t < k) :
      (∑ d ∈ used k (site k c t), centered k f (site k c t)*centered k f (site k c t+k*d)) =
      centered k f (site k c t)*subtotal k f t - centered k f (site k c t)^2 := by
    rw [sum_used hk (site_in hc ht),sum_steps,site_div c ht]
    have hi (a : ℕ) : site k c t+k*((a:ℤ)-c) = site k a t := by unfold site; ring
    simp only [hi,mul_zero,add_zero,← mul_sum,subtotal,sq]
  rw [sum_congr rfl he,sites k _ hk,rows hk,rows hk]
  simp only
  rw [sum_comm (s:=range k) (t:=range k),sum_comm (f:=fun c t => (centered k f (site k c t))^2),
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro t ht
  rw [sum_congr rfl fun c hc => hs c t (mem_range.mp hc) (mem_range.mp ht),
    sum_sub_distrib,← sum_mul]
  simp only [subtotal,sq]

def discount (k : ℕ) (W : ℤ) :=
  8*((k:ℤ)-1)*W-2*k*(6*(k:ℤ))^2

lemma sharpen (safe : Safe (k^2) k f) (hk : 2 ≤ k) :
    bracket k (ends k f) (ends k f) ≤
    2*((k:ℤ)-1)*((k:ℤ)+2)*variance k 0 f-discount k (variance k 0 f) := by
  have h1 : 1≤k := by omega
  have he : (∑ x ∈ Smooth.square k, centered k f x ^ 2) =
      ((k:ℤ)-1)*variance k 0 f := by
    rw [← core_norm safe.sign h1,sum_filter]
    simp only [centered,ite_pow,zero_pow (by decide : 2 ≠ (0:ℕ))]
  have hh (t : ℕ) (ht : t ∈ range k) : subtotal k f t ^ 2 ≤ (6*(k:ℤ))^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (subtotal_bound safe hk (mem_range.mp ht)) _
  have hx := sum_le_sum hh
  rw [sum_const,card_range,nsmul_eq_mul] at hx
  rw [ends,both_cost h1,test_diag safe h1 (by omega),column_product h1,he,
    height_int (by omega : 2*0<k),discount]
  simp only [Nat.cast_zero] at *
  linarith only [hx]

#print axioms sharpen

end Erdos176.Charges
