import Erdos176.Cap.Floors
import Erdos176.Cap.Border

/-! Changing the signs at odd positions converts a large odd-shift
defect into a small even-shift defect. -/
namespace Erdos176.Interior
open Finset Four Stability Cycle Grid Cap
variable {p h : ℕ} [NeZero p] {w G : ZMod p → ℤ}
set_option maxHeartbeats 650000

def flipOdd (G : ZMod p → ℤ) (x : ZMod p) :=
  if x.val%2=0 then G x else -G x

def imbalance (G : ZMod p → ℤ) := |∑ x, flipOdd G x|

omit [NeZero p] in
lemma flipped_binary (hg : binary G) : binary (flipOdd G) := by
  intro x
  have := hg x
  unfold flipOdd
  unfold sign at this ⊢
  split <;> omega

lemma sum_limit (hg : binary G) (d : ZMod p) :
    delta G d + |∑ i, G i| ≤ (p:ℤ) := by
  have hh (i : ZMod p) : 2*gap (G i) (G (i-d)) + (G i+G (i-d)) ≤ 2 ∧
      2*gap (G i) (G (i-d)) - (G i+G (i-d)) ≤ 2 := by
    rcases hg i with h1|h1 <;> rcases hg (i-d) with h2|h2 <;> rw [h1,h2] <;> decide
  have h1 := sum_le_sum (s:=univ) (fun i _ => (hh i).1)
  have h2 := sum_le_sum (s:=univ) (fun i _ => (hh i).2)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sub_shift,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul] at h1 h2
  rw [← le_sub_iff_add_le',abs_le]
  unfold delta
  constructor <;> omega

lemma parity_add (hp : p=2*h) (x y : ZMod p) :
    (x+y).val%2=(x.val+y.val)%2 := by
  rw [ZMod.val_add,Nat.mod_mod_of_dvd _ (show 2 ∣ p from ⟨h,hp⟩)]

lemma even_val (hp : p=2*h) {d : ZMod p} (hd : d ∈ doubles w) :
    d.val%2=0 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hd
  rw [step2,parity_add hp]
  omega

lemma twist_even (hp : p=2*h) {d : ZMod p} (hd : d ∈ doubles w) (G : ZMod p → ℤ) :
    delta (flipOdd G) d = delta G d := by
  apply sum_congr rfl
  intro x _
  have hx := parity_add hp (x-d) d
  rw [sub_add_cancel] at hx
  have he := even_val hp hd
  have h : (x-d).val%2=0 ↔ x.val%2=0 := by omega
  by_cases hz : x.val%2=0 <;> simp [flipOdd,gap,h,hz]

lemma twist_odd (hp : p=2*h) (hh : h%2=1) {d : ZMod p} (hd : d ∈ doubles w)
    (hg : binary G) :
    delta (flipOdd G) (d+(h:ZMod p)) + delta G (d+(h:ZMod p)) = (p:ℤ) := by
  let t := d+(h:ZMod p)
  have ht : t.val%2=1 := by
    rw [show t = d+(h:ZMod p) from rfl,parity_add hp,val_cast h (by omega)]
    have := even_val hp hd
    omega
  have he (x : ZMod p) :
      gap (flipOdd G x) (flipOdd G (x-t)) + gap (G x) (G (x-t)) = 1 := by
    have hx := parity_add hp (x-t) t
    rw [sub_add_cancel] at hx
    by_cases hz : x.val%2=0
    · rw [flipOdd,flipOdd,if_pos hz,if_neg (by omega)]
      rcases hg x with h1|h1 <;> rcases hg (x-t) with h2|h2 <;> rw [h1,h2] <;> decide
    · rw [flipOdd,flipOdd,if_neg hz,if_pos (by omega)]
      rcases hg x with h1|h1 <;> rcases hg (x-t) with h2|h2 <;> rw [h1,h2] <;> decide
  change delta (flipOdd G) t + delta G t = _
  rw [delta,delta,← sum_add_distrib]
  simp [he,ZMod.card]

lemma twist_bounds (hp : p=2*h) (hh : h%2=1) (hg : binary G)
    {d : ZMod p} (hd : d ∈ doubles w) :
    delta G d ≤ (p:ℤ)-imbalance G ∧ imbalance G ≤ delta G (d+(h:ZMod p)) := by
  have hx := sum_limit (flipped_binary hg) d
  have hy := sum_limit (flipped_binary hg) (d+(h:ZMod p))
  rw [twist_even hp hd] at hx
  unfold imbalance
  have := twist_odd hp hh hd hg
  omega

lemma even_total (hp : p=2*h) (hw : binary w) (ha : anti w h) (hh : h%2=1)
    (hg : binary G) :
    4*amount G (doubles w) = 2*amount G univ-(imbalance G)^2 := by
  have hx := all_delta (flipped_binary hg)
  have hy := odd_even_split hp hw ha hh (delta G)
  have hz := odd_even_split hp hw ha hh (delta (flipOdd G))
  have hs := sum_congr (s₁:=doubles w) rfl (fun _ hd => twist_even hp hd G)
  have ho := sum_congr (s₁:=doubles w) rfl (fun _ hd => twist_odd hp hh hd hg)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,count_doubles hp hw ha] at ho
  have hp' : (p:ℤ)=2*h := by exact_mod_cast hp
  rw [imbalance,sq_abs]
  unfold amount
  linarith only [hx,hy,hz,hs,ho,congrArg (fun z : ℤ => z*p) hp']

end Erdos176.Interior
