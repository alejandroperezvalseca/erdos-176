import Erdos176.Cycle.Cyclic

/-! Read an arithmetic progression in either orientation, including the three positions beyond its endpoint. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

lemma reverse_sum (F : ℕ → ℤ) (k : ℕ) :
    (∑ i ∈ range k, F i) = ∑ i ∈ range k, F (k-1-i) := by
  symm
  refine sum_bij (fun i _ => k-1-i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi ⊢
    dsimp
    omega
  · intro i hi j hj he
    rw [mem_range] at hi hj
    dsimp at he
    omega
  · intro i hi
    rw [mem_range] at hi
    refine ⟨k-1-i,mem_range.mpr (by omega),?_⟩
    dsimp
    omega
  · intro i _
    rfl

lemma signed_small (safe : Safe (k^2) k f) (A D : ℤ)
    (hd : D ≠ 0) (ha : 0 ≤ A) (ha' : A < (k:ℤ)^2)
    (hb : 0 ≤ A+((k-1:ℕ):ℤ)*D) (hb' : A+((k-1:ℕ):ℤ)*D < (k:ℤ)^2) :
    |∑ i ∈ range k, f (A+i*D).toNat| ≤ 1 := by
  rcases lt_or_gt_of_ne hd with h|h
  · let B := A+((k-1:ℕ):ℤ)*D
    have eB : (B.toNat:ℤ) = B := Int.toNat_of_nonneg hb
    have eD : ((-D).toNat:ℤ) = -D := Int.toNat_of_nonneg (by omega)
    have hh : B.toNat+(k-1)*(-D).toNat<k^2 := by
      have hh' : (B.toNat:ℤ)+((k-1:ℕ):ℤ)*(-D).toNat < (k:ℤ)^2 := by
        rw [eB,eD]
        unfold B
        linarith
      exact_mod_cast hh'
    have he : (∑ i ∈ range k, f (A+i*D).toNat) = ap k f B.toNat (-D).toNat := by
      rw [reverse_sum]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have hx : A+((k-1-i:ℕ):ℤ)*D=((B.toNat+i*(-D).toNat:ℕ):ℤ) := by
        rw [Nat.cast_add,Nat.cast_mul,eB,eD,Nat.cast_sub (show i≤k-1 by omega)]
        unfold B
        ring
      rw [hx,Int.toNat_natCast]
    rw [he]
    exact safe.small _ _ (by omega) hh
  · have eA := Int.toNat_of_nonneg ha
    have eD := Int.toNat_of_nonneg h.le
    have hh : A.toNat+(k-1)*D.toNat<k^2 := by
      have hh' : (A.toNat:ℤ)+((k-1:ℕ):ℤ)*D.toNat < (k:ℤ)^2 := by rwa [eA,eD]
      exact_mod_cast hh'
    have he : (∑ i ∈ range k, f (A+i*D).toNat) = ap k f A.toNat D.toNat := by
      apply sum_congr rfl
      intro i _
      have hx : A+i*D=((A.toNat+i*D.toNat:ℕ):ℤ) := by rw [Nat.cast_add,Nat.cast_mul,eA,eD]
      rw [hx,Int.toNat_natCast]
    rw [he]
    exact safe.small _ _ (by omega) hh

def pos (k i j t : ℕ) : ℤ := ((k:ℤ)+1)*j+t*((i:ℤ)-j)

def path (k : ℕ) (f : ℕ → ℤ) (i j t : ℕ) := f (pos k i j t).toNat

def deep (k i : ℕ) := 3 ≤ i ∧ i+3<k
instance (k i : ℕ) : Decidable (deep k i) := by unfold deep; infer_instance

lemma pos_end (k i j : ℕ) : pos k i j (k+1)=((k:ℤ)+1)*i := by
  unfold pos
  push_cast
  ring

lemma pos_back (i j t : ℕ) (ht : t ≤ k+1) :
    pos k i j t = pos k j i (k+1-t) := by
  unfold pos
  rw [Nat.cast_sub ht,Nat.cast_add,Nat.cast_one]
  ring

lemma pos_middle {i j t : ℕ} (hi : i<k) (hj : j<k) (hne : i≠j)
    (ht : 0<t) (ht' : t ≤ k) :
    0 ≤ pos k i j t ∧ pos k i j t < ((k:ℤ)-1)*(k+1) := by
  have ht1 : (1:ℤ) ≤ t := by omega
  have ht2 : (1:ℤ) ≤ k+1-t := by omega
  have he (u v : ℕ) (hu : u<k) (hv : v<k) (hne : u≠v) :
      0 ≤ pos k u v t ∧ pos k u v t < ((k:ℤ)-1)*(k+1) := by
    unfold pos
    have h1 : (u:ℤ) ≤ k-1 := by omega
    have h2 : (v:ℤ) ≤ k-1 := by omega
    have h3 := mul_nonneg (Nat.cast_nonneg (α:=ℤ) t) (Nat.cast_nonneg (α:=ℤ) u)
    have h4 := mul_nonneg (show (0:ℤ) ≤ k+1-t by omega) (Nat.cast_nonneg (α:=ℤ) v)
    have h5 := mul_le_mul_of_nonneg_right ht1 (sub_nonneg.mpr h1)
    have h6 := mul_le_mul_of_nonneg_right ht2 (sub_nonneg.mpr h2)
    have h7 : (u:ℤ)+v < 2*(k-1:ℤ) := by omega
    constructor <;> linarith
  exact he i j hi hj hne

lemma pos_forward {i j t : ℕ} (hi : deep k i) (hj : j<k) (ht : t ≤ 3) :
    0 ≤ pos k i j (k+1+t) ∧ pos k i j (k+1+t) < ((k:ℤ)-1)*(k+1) := by
  unfold deep at hi
  unfold pos
  push_cast
  have h1 : (3:ℤ) ≤ i := by omega
  have h2 : (i:ℤ)+3 ≤ k-1 := by omega
  have ht' : (t:ℤ) ≤ 3 := by omega
  have h3 : (j:ℤ) < k+1 := by omega
  have h4 : (i:ℤ) < k+1 := by omega
  have he := mul_le_mul_of_nonneg_right h1 (show (0:ℤ) ≤ k+1 by omega)
  have he' := mul_le_mul_of_nonneg_right h2 (show (0:ℤ) ≤ k+1 by omega)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α:=ℤ) j),
    mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α:=ℤ) i)]

end Erdos176.Cycle
