import Erdos176.Linear.Row

/-! Regroup both orientations by their common endpoint, including the last row. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def face (k : ℕ) (v f : ℕ → ℤ) (j : ℕ) :=
  Stability.total k (fun a d => slot v 0 a d * slot f j a d) +
  Stability.total k (fun a d => slot v k a d * slot f (k-j) a d)

lemma face_eq (k j : ℕ) (hj : j ≤ k) (v f : ℕ → ℤ) :
    face k v f j =
      ∑ c ∈ range k, ∑ b ∈ range k,
        (v (c*k+b) * ap k f (c*(k-j)+b) j - v (c*k+b)*f (c*k+b)) := by
  let G (c r : ℕ) := ∑ b ∈ range k, v (c*k+b)*f (c*(k-j)+b+r*j)
  have he (c : ℕ) : c*(k-j)+c*j=c*k := by rw [← mul_add,Nat.sub_add_cancel hj]
  have hx (c b : ℕ) : c*(k-j)+b+c*j=c*k+b := by have := he c; omega
  have he1 (c b d : ℕ) : c*(k-j)+b+(c+d)*j=c*k+b+j*d := by
    rw [add_mul,mul_comm d j]
    have := he c
    omega
  have he2 (c b d : ℕ) : (c+d)*(k-j)+b+c*j=c*k+b+(k-j)*d := by
    rw [add_mul,mul_comm d (k-j)]
    have := he c
    omega
  have eq : face k v f j = ∑ t ∈ range (k-1), ∑ c ∈ range (k-(t+1)),
        (G c (c+(t+1)) + G (c+(t+1)) c) := by
    simp only [face,Stability.total,slot,width,zero_mul,add_zero,blocks,
      G,he1,he2,show ∀ c b d : ℕ, (c+d)*k+b=c*k+b+k*d from fun c b d => by ring,
      sum_add_distrib]
  rw [eq,orient]
  apply sum_congr rfl
  intro c _
  unfold G
  conv => lhs; lhs; rw [sum_comm]
  simp only [ap,hx,mul_sum, sum_sub_distrib]

def cost (k t : ℕ) : ℤ :=
  if t<k-1 then 10*(k:ℤ) else 2*(k:ℤ)^2

lemma row_estimate (safe : Safe (size k) k f) (hk : 7 ≤ k)
    (hj : 0<j) (hl : j≤k) (t : ℕ) (hb : b<k) :
    |ap k (e k f) (t*(k-j)+b) j-e k f (t*k+b)| ≤ cost k t := by
  have he := abs_le.mp (e_abs safe.sign k (t*k+b))
  by_cases hv : j=k
  · subst j
    rw [tsub_self,mul_zero,zero_add,e_zero _ _ hb,zero_sub,abs_neg]
    unfold cost
    have := Nat.mul_le_mul_right k (by omega : 1 ≤ k)
    have hh : (k:ℤ) ≤ (k:ℤ)^2 := by nlinarith
    split <;> rw [abs_le] <;> omega
  have hx : ap k (e k f) (t*(k-j)+b) j =
      (k:ℤ)*ap k f (t*(k-j)+b) j-ap k (G k f) (t*(k-j)+b) j := by
    simp only [ap,e,sum_sub_distrib,mul_sum]
  have hg := abs_le.mp (G_sum safe (by omega) hj (by omega) (t*(k-j)+b))
  rw [hx,abs_le,cost]
  split
  next h =>
    obtain ⟨hl,hu⟩ := abs_le.mp (row_fit safe (by omega) hj (by omega) h hb)
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℤ) k),
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℤ) k),hg,he]
  next =>
    obtain ⟨hl,hu⟩ := abs_le.mp (ap_abs safe.sign k (t*(k-j)+b) j)
    have ht : 7*(k:ℤ) ≤ (k:ℤ)^2 := by nlinarith
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℤ) k),
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℤ) k),hg,he,ht]

lemma face_abs (safe : Safe (size k) k f) (hk : 7 ≤ k)
    (hj : 0<j) (hl : j≤k) {v : ℕ → ℤ} {u : ℤ} (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ u) :
    |face k v (e k f) j| ≤ 12*u*(k:ℤ)^3 := by
  have hh (t : ℕ) (_ : t ∈ range k) :
      |∑ b ∈ range k, (v (t*k+b) * ap k (e k f) (t*(k-j)+b) j -
          v (t*k+b)*e k f (t*k+b))| ≤ k*(u*cost k t) := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have he : (k:ℤ)*(u*cost k t) = ∑ _ ∈ range k, u*cost k t := by simp
    rw [he]
    apply sum_le_sum
    intro b hb
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (hv _) (row_estimate safe hk hj hl t (mem_range.mp hb))
      (abs_nonneg _) hu
  rw [face_eq k j hl]
  refine le_trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hh)) ?_
  have h0 : ∑ t ∈ range k, cost k t =
      ((k:ℤ)-1)*(10*k)+2*(k:ℤ)^2 := by
    have hx := sum_range_succ (cost k) (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hx
    rw [hx,show cost k (k-1)=2*(k:ℤ)^2 by simp [cost]]
    have he (t : ℕ) (ht : t ∈ range (k-1)) : cost k t=10*(k:ℤ) :=
      if_pos (mem_range.mp ht)
    rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ k)]
    simp
  rw [← mul_sum,← mul_sum,h0]
  linarith only [mul_nonneg hu (sq_nonneg (k:ℤ))]

end Erdos176.Linear
