import Erdos176.Linear.Energy

/-! Mixed residues absorb the endpoint mass. Each complete additional column is mixed. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable [NeZero k]

def mixed (k H : ℕ) [NeZero k] (f : ℕ → ℤ) : Finset (ZMod k) :=
  univ.filter (fun t => (k:ℤ) ≤ (H:ℤ)^12 * (k-|ap k f t.val k|))

lemma in_mixed (k H : ℕ) [NeZero k] (f : ℕ → ℤ) (x : ℕ) :
    (x:ZMod k) ∈ mixed k H f ↔ (k:ℤ) ≤ (H:ℤ)^12 * (k-|G k f x|) := by
  simp only [mixed,mem_filter,mem_univ,true_and,G,ZMod.val_natCast]

lemma initial (safe : Safe (size k+m) k f) (hk : 2 ≤ k) (hm : m≤k)
    (hH : 2≤H) (ht : t<m) : (t:ZMod k) ∈ mixed k H f := by
  rw [in_mixed,G,Nat.mod_eq_of_lt (by omega : t<k)]
  have he := safe.small t k (by omega) (by unfold size;omega)
  have hl : (2:ℤ) ≤ H^12 := by
    exact_mod_cast hH.trans (Nat.le_self_pow (by decide : 12 ≠ 0) H)
  linarith only [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ (k:ℤ)-|ap k f t k| by omega),he,show (2:ℤ)≤k by omega]

def toll (R : Finset (ZMod k)) (f : ℕ → ℤ) (a d : ℕ) :=
  if (a:ZMod k) ∈ R then |Z k f a d| else 0

def mass (R : Finset (ZMod k)) (f : ℕ → ℤ) :=
  Stability.total k (toll R f)

omit [NeZero k] in
lemma toll_pos (R : Finset (ZMod k)) (f : ℕ → ℤ) (a d : ℕ) :
    0 ≤ toll R f a d := by
  unfold toll
  split <;> simp

omit [NeZero k] in
lemma mass_pos (R : Finset (ZMod k)) (f : ℕ → ℤ) : 0 ≤ mass R f := by
  unfold mass Stability.total
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => toll_pos _ _ _ _

lemma local_cost (safe : Safe (size k) k f) (hk : 1≤k) (H a d : ℕ) :
    2*(k:ℤ)*toll (mixed k H f) f a d ≤
      (H:ℤ)^12 * (Z k f a d*e k f a+Z k f a d*e k f (a+k*d)) := by
  have he : G k f (a+k*d) = G k f a := by rw [G,Nat.add_mul_mod_self_left,G]
  have hw : Z k f a d * G k f a ≤ |Z k f a d| * |G k f a| := by
    rw [← abs_mul]
    exact le_abs_self _
  obtain ⟨hl,hr⟩ := Z_hit safe hk a d
  have hx : 2*((k:ℤ)-|G k f a|)*|Z k f a d| ≤
      Z k f a d*e k f a+Z k f a d*e k f (a+k*d) := by
    unfold e
    rw [he]
    linarith only [hw,congrArg (fun x => (k:ℤ)*x) hl,congrArg (fun x => (k:ℤ)*x) hr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity))
  unfold toll
  split
  next h =>
    have hu := (in_mixed _ _ _ _).mp h
    linarith only [mul_le_mul_of_nonneg_right hu (abs_nonneg (Z k f a d))]
  rw [mul_zero]
  have hp : 0 ≤ (k:ℤ)-|G k f a| := sub_nonneg.mpr (ap_abs safe.sign _ _ _)
  positivity

lemma mass_cost (safe : Safe (size k) k f) (hk : 1≤k) (H : ℕ) :
    2*(k:ℤ)*mass (mixed k H f) f ≤ (H:ℤ)^12 * energy k f 0 := by
  have hu := total_mono (k:=k) (fun a d _ _ _ => local_cost safe hk H a d)
  simpa only [mass,energy,read,slot,Nat.sub_zero,zero_mul,add_zero,
    Stability.total,mul_sum,← sum_add_distrib] using hu

theorem mass_bound (safe : Safe (size k) k f) (hk : 7≤k) (hH : 1≤H)
    (hl : H^100 ≤ k) : (H:ℤ)^13 * mass (mixed k H f) f ≤ 50*(k:ℤ)^3 := by
  have he := energy_bound safe hk (M:=H^25) (Nat.one_le_pow _ _ hH)
    (by rw [← pow_mul];exact hl)
  rw [Nat.cast_pow] at he
  have hu := mass_cost safe (by omega) H
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<2*k by omega)
  linarith only [he,mul_le_mul_of_nonneg_left hu (show 0≤(H:ℤ)^13 by positivity)]

end Erdos176.Linear
