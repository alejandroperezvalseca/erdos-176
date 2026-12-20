import Erdos176.Center.Trim
import Erdos176.Stability.Votes

/-! For an odd number of entries the squared sum plus the total variance is at least one full square. -/
namespace Erdos176.Odd
open Finset Four Stability Cycle Center
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {s : ℤ} {r : ℕ}

def objective (s : ℤ) (r : ℕ) (g : ℕ → ℤ) :=
  (∑ i ∈ range r, g i)^2 + ∑ i ∈ range r, (s^2-g i^2)

lemma minimize (hs : 0 ≤ s) (ho : r%2=1) (t : ℕ) (ht : t≤r)
    (g : ℕ → ℤ) (hb : ∀ i, |g i|≤s) (hg : ∀ i, t ≤ i → i < r → g i=s ∨ g i= -s) :
    s^2 ≤ objective s r g := by
  induction t generalizing g with
  | zero =>
    let e (i : ℕ) : ℤ := if g i=s then 1 else -1
    have he : Period.Signs e := by intro i;unfold e;split <;> simp
    have hp := Period.sum_parity he r 0 1
    simp only [ap,mul_one,zero_add] at hp
    have hn : (∑ i ∈ range r, e i) ≤ -1 ∨ 1 ≤ (∑ i ∈ range r, e i) := by omega
    have hh : (∑ i ∈ range r, g i)=s*∑ i ∈ range r, e i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have := hg i (Nat.zero_le _) (mem_range.mp hi)
      unfold e
      split <;> simp <;> omega
    have hz : (∑ i ∈ range r, (s^2-g i^2))=0 := by
      apply sum_eq_zero
      intro i hi
      rcases hg i (Nat.zero_le _) (mem_range.mp hi) with h|h <;> rw [h] <;> ring
    rw [objective,hh,hz,add_zero,mul_pow]
    have h1 : (1:ℤ) ≤ (∑ i ∈ range r, e i)^2 := by rcases hn with h|h <;> nlinarith
    simpa using mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
  | succ t ih =>
    let a := ∑ i ∈ (range r).erase t, g i
    let x := if 0≤a then -s else s
    let h (i : ℕ) := if i=t then x else g i
    have hx : x=s ∨ x= -s := by unfold x;split <;> simp
    have he (i : ℕ) (hi : i≠t) : h i=g i := if_neg hi
    have hr : h t=x := if_pos rfl
    have hh : ∀ i, |h i| ≤ s := by
      intro i
      by_cases hi : i=t
      · rw [hi,hr,abs_le];omega
      rw [he i hi]
      exact hb i
    have hc : ∀ i, t ≤ i → i < r → h i=s ∨ h i= -s := by
      intro i hi h'
      by_cases hu : i=t
      · rw [hu,hr];exact hx
      rw [he i hu]
      exact hg i (by omega) h'
    refine le_trans (ih (by omega) h hh hc) ?_
    have hm : t ∈ range r := mem_range.mpr ht
    have ha : (∑ i ∈ (range r).erase t, h i)=a :=
      sum_congr rfl (fun i hi => he i (mem_erase.mp hi).1)
    have hv : (∑ i ∈ (range r).erase t, (s^2-h i^2)) =
        ∑ i ∈ (range r).erase t, (s^2-g i^2) := by
      exact sum_congr rfl (fun i hi => by rw [he i (mem_erase.mp hi).1])
    have hl : a*x ≤ a*g t := by
      have htt := abs_le.mp (hb t)
      unfold x
      split
      · exact mul_le_mul_of_nonneg_left htt.1 (by assumption)
      exact mul_le_mul_of_nonpos_left htt.2 (by omega)
    unfold objective
    rw [← sum_erase_add _ h hm,← sum_erase_add _ g hm,← sum_erase_add _ (fun i => s^2-h i^2) hm,
      ← sum_erase_add _ (fun i => s^2-g i^2) hm,ha,hv,hr]
    change (a+x)^2+_ ≤ (a+g t)^2+_
    linarith only [hl]

lemma odd_variance (hs : 0 ≤ s) (ho : r%2=1)
    (g : ℕ → ℤ) (hb : ∀ i, |g i|≤s) {z : ℤ} (hz : |∑ i ∈ range r, g i|≤z) :
    s^2-z^2 ≤ ∑ i ∈ range r, (s^2-g i^2) := by
  have he := minimize hs ho r le_rfl g hb (by intro i hi hr;omega)
  have hh := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hh
  unfold objective at he
  linarith only [he,hh]

end Erdos176.Odd
