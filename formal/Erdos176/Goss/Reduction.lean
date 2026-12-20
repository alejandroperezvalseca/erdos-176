import Erdos176.Period.Balance

/-! A sufficient quadratic inequality for the conjectured bound at k².
There is no assumption of primality. The even case is unconditional. -/
namespace Erdos176.Goss
open Finset

/-- At every even length, vanishing on adjacent windows forces period k. -/
theorem even_case (k : ℕ) (hk : 2 ≤ k) (he : k%2=0) :
    ForcesTwo (k^2) k := by
  intro f hf
  by_contra hb
  have avoid (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (hu : a+(k-1)*d ≤ k^2) :
      |ap k f a d| < 2 := lt_of_not_ge (fun h => hb ⟨a,d,ha,hd,hu,h⟩)
  have zero (a : ℕ) (ha : 0 < a) (hu : a+(k-1) ≤ k^2) : ap k f a 1 = 0 := by
    have pe (m : ℕ) (hm : m ≤ k) : ap m f a 1 % 2 = (m:ℤ)%2 := by
      induction m with
      | zero => simp [ap]
      | succ m ih =>
        have hh := Cert.sign_of_sq (hf (a+m*1) (by omega) (by omega))
        specialize ih (by omega)
        unfold ap at ih ⊢
        rw [sum_range_succ]
        omega
    have h := avoid a 1 ha (by decide) (by omega)
    rw [abs_lt] at h
    have := pe k le_rfl
    omega
  have equal (i : ℕ) (hi : i < k) : f (1+i*k)=f 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := Nat.mul_le_mul_right k hi
      have hh : 1+i*k+1+(k-1) ≤ k^2 := by
        rw [Nat.succ_mul,Nat.succ_mul] at h
        rw [sq]
        omega
      have hm := Period.step_move k (1+i*k) 1 f
      rw [zero _ (by omega) hh,zero _ (by omega) (by omega),mul_one] at hm
      rw [Nat.succ_mul,← add_assoc,← ih (by omega)]
      omega
  have le : 1+(k-1)*k ≤ k^2 := by
    have : 0 < k*k := Nat.mul_pos (by omega) (by omega)
    rw [sq,Nat.sub_mul,one_mul]
    omega
  have h := avoid 1 k (by decide) (by omega) le
  have hs : ap k f 1 k = k*f 1 := by
    unfold ap
    rw [sum_congr (s₂ := range k) (g := fun _ => f 1) rfl
        (fun i hi => equal i (mem_range.mp hi))]
    simp
  rw [hs,abs_lt] at h
  rcases Cert.sign_of_sq (hf 1 (by decide) (by omega)) with h1|h1 <;>
    rw [h1] at h <;> simp only [mul_neg,mul_one] at h <;> omega

/-- Twice the energy for d ≤ k, and weight k-3 for the only remaining step. -/
def energy (k : ℕ) (f : ℕ → ℤ) : ℤ :=
  2 * (∑ d ∈ range k, ∑ a ∈ range (k^2-(k-1)*(d+1)), (ap k f (a+1) (d+1))^2) +
  ((k:ℤ)-3) * (ap k f 1 (k+1))^2

/-- A sum of nested intervals, plus the coordinates spaced by (k+1)/2. -/
def diagonal (k : ℕ) (f : ℕ → ℤ) : ℤ :=
  (∑ t ∈ range (k-1), ∑ a ∈ range (k^2-2*t), (f (1+t+a))^2) +
  (k:ℤ) * (∑ i ∈ range (2*k-1), f (1+i*((k+1)/2))^2)

def Nonnegative (k : ℕ) : Prop := ∀ f : ℕ → ℤ, diagonal k f ≤ energy k f

private lemma twice_sum (m : ℕ) :
    2 * (∑ t ∈ range m, (t:ℤ)) = m*((m:ℤ)-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

lemma budget (k : ℕ) (hk : 3 ≤ k) :
    2 * (∑ d ∈ range k, ((k^2-(k-1)*(d+1):ℕ):ℤ)) = (k:ℤ)^3+k := by
  have he (d : ℕ) (hd : d ∈ range k) :
      ((k^2-(k-1)*(d+1):ℕ):ℤ) = (k:ℤ)^2-((k:ℤ)-1)*(d+1) := by
    have h : (k-1)*(d+1) ≤ k^2 := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (mem_range.mp hd)
    rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    ring
  rw [sum_congr rfl he, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const,
    sum_const, card_range, nsmul_eq_mul,nsmul_eq_mul]
  have h := congrArg (fun x : ℤ => (1-(k:ℤ))*x) (twice_sum k)
  dsimp only at h
  linarith

lemma diagonal_mass (k : ℕ) (hk : 3 ≤ k) (ho : k%2 = 1) (f : ℕ → ℤ)
    (hf : ∀ i, 0 < i → i ≤ k^2 → f i ^ 2 = 1) :
    diagonal k f = (k:ℤ)^3 + 2*k - 2 := by
  have lo : 2*k ≤ k^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have he (t : ℕ) (ht : t ∈ range (k-1)) :
      (∑ a ∈ range (k^2-2*t), f (1+t+a)^2) = (k:ℤ)^2 - 2*t := by
    rw [mem_range] at ht
    have h (a : ℕ) (ha : a ∈ range (k^2-2*t)) : f (1+t+a)^2 = 1 := by
      rw [mem_range] at ha
      apply hf <;> omega
    rw [sum_congr rfl h,sum_const,card_range,nsmul_eq_mul,
      Nat.cast_sub (by omega : 2*t ≤ k^2)]
    push_cast
    ring
  have hs (i : ℕ) (hi : i ∈ range (2*k-1)) : f (1+i*((k+1)/2))^2=1 := by
    rw [mem_range] at hi
    apply hf _ (by omega)
    have h := Nat.mul_le_mul_right ((k+1)/2) (show i ≤ (k-1)*2 by omega)
    rw [mul_assoc,show 2*((k+1)/2)=k+1 by omega,Nat.sub_mul,one_mul,
      Nat.mul_add,mul_one] at h
    rw [sq] at lo ⊢
    omega
  rw [diagonal,sum_congr rfl he,sum_congr rfl hs,sum_sub_distrib,← mul_sum,
    twice_sum,sum_const,card_range,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub (by omega : 1 ≤ 2*k)]
  push_cast
  ring

/-- Nonnegativity of the displayed form suffices, with a gap of one. -/
theorem of_nonnegative (k : ℕ) (hk : 3 ≤ k) (ho : k%2=1) (hQ : Nonnegative k) :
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
  rw [budget k hk] at ha
  have he : 1+(k-1)*(k+1) ≤ k^2 := by
    have : 0 < k*k := Nat.mul_pos (by omega) (by omega)
    rw [Nat.sub_mul,one_mul,Nat.mul_add,mul_one,sq]
    omega
  have hc := mul_le_mul_of_nonneg_left (h 1 (k+1) (by decide) (by omega) he)
    (by omega : (0:ℤ) ≤ (k:ℤ)-3)
  have h0 := hQ f
  rw [diagonal_mass k hk ho f hf,energy] at h0
  linarith

end Erdos176.Goss
#print axioms Erdos176.Goss.even_case
#print axioms Erdos176.Goss.of_nonnegative
