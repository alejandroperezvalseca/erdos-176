import Erdos176.Goss.Reduction

/-! A second set of integer weights. Its last progression has weight (3k - 13)/2. -/
namespace Erdos176.Goss
open Finset
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


/-- Remove the innermost of the nested intervals. Add (k-1)/2 on each multiple
of the half-period, including both endpoints of the word. -/
def variantDiag (k : ℕ) (f : ℕ → ℤ) : ℤ :=
  diagonal k f - (∑ a ∈ range (k^2-2*(k-2)), f (1+(k-2)+a)^2) +
    (((k:ℤ)-1)/2)*(∑ i ∈ range (2*k-1), f (1+i*((k+1)/2))^2)

def variantEnergy (k : ℕ) (f : ℕ → ℤ) : ℤ :=
  energy k f + (((k:ℤ)-7)/2)*(ap k f 1 (k+1))^2

def Variant (k : ℕ) := ∀ f : ℕ → ℤ, variantDiag k f ≤ variantEnergy k f

lemma variant_mass (k : ℕ) (hk : 7 ≤ k) (ho : k%2=1) (f : ℕ → ℤ)
    (hf : ∀ i, 0<i → i≤k^2 → f i^2=1) :
    variantDiag k f=(k:ℤ)^3+2*k-2+((k:ℤ)-7)/2 := by
  have hh : 2*k≤k^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  have he (a : ℕ) (ha : a ∈ range (k^2-2*(k-2))) : f (1+(k-2)+a)^2=1 := by
    rw [mem_range] at ha
    apply hf <;> omega
  have hs (i : ℕ) (hi : i ∈ range (2*k-1)) : f (1+i*((k+1)/2))^2=1 := by
    rw [mem_range] at hi
    apply hf _ (by omega)
    have h := Nat.mul_le_mul_right ((k+1)/2) (show i ≤ (k-1)*2 by omega)
    rw [mul_assoc,show 2*((k+1)/2)=k+1 by omega,Nat.sub_mul,one_mul,
      Nat.mul_add,mul_one] at h
    rw [sq] at hh ⊢
    omega
  rw [variantDiag,diagonal_mass k (by omega) ho f hf,sum_congr rfl he,sum_congr rfl hs,
    sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_sub (by omega : 2*(k-2)≤k^2),Nat.cast_sub (by omega : 1≤2*k),
    Nat.cast_mul,Nat.cast_sub (by omega : 2≤k)]
  push_cast
  have ht : 2*(((k:ℤ)-1)/2)=(k:ℤ)-1 := by omega
  have hu : 2*(((k:ℤ)-7)/2)=(k:ℤ)-7 := by omega
  linarith only [ht,hu,congrArg (fun z : ℤ => z*k) ht]

theorem of_variant (k : ℕ) (hk : 7 ≤ k) (ho : k%2=1) (hQ : Variant k) :
    ForcesTwo (k^2) k := by
  intro f hf
  by_contra hb
  have h (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (hu : a+(k-1)*d ≤ k^2) :
      (ap k f a d)^2 ≤ 1 := by
    apply Period.ap_sq_le_one
    have : |ap k f a d| < 2 := lt_of_not_ge (fun h' => hb ⟨a,d,ha,hd,hu,h'⟩)
    omega
  have hh (d : ℕ) (hd : d ∈ range k) :
      (∑ a ∈ range (k^2-(k-1)*(d+1)), (ap k f (a+1) (d+1))^2) ≤
        ((k^2-(k-1)*(d+1):ℕ):ℤ) := by
    have hw : (∑ a ∈ range (k^2-(k-1)*(d+1)), (ap k f (a+1) (d+1))^2) ≤
        ∑ _ ∈ range (k^2-(k-1)*(d+1)), (1:ℤ) := by
      apply sum_le_sum
      intro a ha
      rw [mem_range] at ha
      apply h <;> omega
    simpa using hw
  have ha := mul_le_mul_of_nonneg_left (sum_le_sum hh) (by decide : (0:ℤ) ≤ 2)
  rw [budget k (by omega)] at ha
  have he : 1+(k-1)*(k+1) ≤ k^2 := by
    have : 0 < k*k := Nat.mul_pos (by omega) (by omega)
    rw [Nat.sub_mul,one_mul,Nat.mul_add,mul_one,sq]
    omega
  have hc := mul_le_mul_of_nonneg_left (h 1 (k+1) (by decide) (by omega) he)
    (by omega : (0:ℤ) ≤ (k:ℤ)-3+((k:ℤ)-7)/2)
  have h0 := hQ f
  rw [variant_mass k hk ho f hf,variantEnergy,energy] at h0
  linarith only [ha,hc,h0]


end Erdos176.Goss
