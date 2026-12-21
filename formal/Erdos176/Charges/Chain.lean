import Erdos176.Layers.Upper
import Erdos176.Layers.Norm

/-! Keep a separate charge function for each strip in the comparison across column pairs. -/
namespace Erdos176.Charges
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

structure Price where
  bill : ℕ → ℤ → ℤ
  floor : ℕ → ℤ

def stock (k h j : ℕ) (f : ℕ → ℤ) (F : ℤ → ℤ) :=
  ∑ d ∈ (group k h f).erase (h:ZMod (k+1)), F (pairCount k h j f d)

def Price.Covers (c : Price) (k h M : ℕ) (f : ℕ → ℤ) :=
  ∀ j<M, c.floor j ≤ stock k h j f (c.bill j)

def net (F : ℕ → ℕ → ℤ) (j : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, m => F j m + least (fun l => key (net F (j+1) n) (m-l)) 4

def bottom (F : ℕ → ℕ → ℤ) (M p : ℕ) := least (key (net F 0 M)) p

theorem net_le (F : ℕ → ℕ → ℤ) (m : ℕ → ℕ) (R : ℕ → ℤ)
    (hc : ∀ i<M, F i (m i) ≤ R i)
    (hm : ∀ i<M, m (i+1) ≤ m i ∧ m i ≤ m (i+1)+4) (n : ℕ) (hn : j+n=M) :
    (∑ i ∈ range j, R i)+net F j n (m j) ≤ ∑ i ∈ range M, R i := by
  induction n generalizing j with
  | zero => simp [net,← hn]
  | succ n ih =>
    have hj : j<M := by omega
    obtain ⟨hl,hu⟩ := hm j hj
    have hr := ih (j:=j+1) (by omega)
    rw [sum_range_succ] at hr
    rw [net]
    have he := least_le (fun l => key (net F (j+1) n) (m j-l))
      (show m j-m (j+1) ≤ 4 by omega)
    dsimp only at he
    rw [key_apply,show m j-(m j-m (j+1))=m (j+1) by omega] at he
    linarith only [hr,hc j hj,he]

/-- Every charge at every depth can be arbitrary, provided the minimum is nonnegative. -/
lemma total (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hg : 8*M ≤ k+1) (F : ℕ → ℕ → ℤ) (R : ZMod (k+1) → ℕ → ℤ)
    (hc : ∀ d i, i<M → F i (Layers.count k h f d i) ≤ R d i)
    (ht : 0 ≤ bottom F M (k+1)) (d : ZMod (k+1)) :
    0 ≤ ∑ i ∈ range M, R d i := by
  have hh := (skew_bounds safe hk hp (by omega : 2*0 < k) d).1
  have hi : Layers.count k h f d 0 ≤ k+1 := by unfold Layers.count;omega
  have he := ht.trans (least_le _ hi)
  rw [key_apply] at he
  have hx := net_le F (Layers.count k h f d) (R d) (hc d)
    (fun i hi => two_delete safe.sign h (by omega) d) M (zero_add _)
  simpa only [range_zero,sum_empty,zero_add] using
    le_trans (add_le_add_right he (∑ i ∈ range 0, R d i)) hx

variable {g : Choice} {c : Price} {w : ℕ → ℤ}

def reduction (g : Choice) (k : ℕ) := 72*((k:ℤ)-1)*Coupling.factor g k
def rate (g : Choice) (k : ℕ) := Layers.slope g k - reduction g k
def offset (g : Choice) (k : ℕ) := Layers.start g k + 18*k*(6*(k:ℤ))^2*Coupling.factor g k

def adjusted (g : Choice) (k j : ℕ) : Row :=
  {Layers.row g k 0 j with
   b := coeffW g k j + if j=1 then ((k:ℤ)-3-2)*reduction g k*k else 0}

def limit (g : Choice) (k : ℕ) :=
  (k:ℤ)*(k-3)*(offset g k+8*((k:ℤ)+1)*(k-3)*rate g k +
    g.scale k*∑ j ∈ range g.M, g.charge k j)

def entry (g : Choice) (k : ℕ) (c : Price) (w : ℕ → ℤ) (j m : ℕ) :=
  2*(adjusted g k j).relax m - w j*c.bill j m

def bound (g : Choice) (k : ℕ) (c : Price) (w : ℕ → ℤ) :=
  ∑ j ∈ range g.M, ((adjusted g k j).distinctive+w j*c.floor j)

lemma lower (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hg : 8*g.M ≤ k+1) (hw : ∀ j ∈ range g.M, 0 ≤ w j)
    (ht : 0 ≤ bottom (entry g k c w) g.M (k+1))
    (hf : c.Covers k h g.M f) :
    bound g k c w ≤ ∑ j ∈ range g.M, rowSum (adjusted g k j) k j f := by
  let R (d : ZMod (k+1)) (j : ℕ) :=
    readPair (adjusted g k j) k h j f d - w j*c.bill j (pairCount k h j f d)
  have hc : ∀ d j, j < g.M → entry g k c w j (Layers.count k h f d j) ≤ R d j := by
    intro d j hj
    unfold entry R
    rw [as_int]
    apply sub_le_sub _ le_rfl
    have he := pair_row safe hk hp (by omega : 2*j < k) (adjusted g k j) rfl
      (span_eq (j:=j) (k:=k) g 0 (by omega)) d
    simpa only [Row.entry,show (adjusted g k j).mult=0 from rfl,zero_mul,sub_zero] using he
  have he := sum_nonneg (s:=(group k h f).erase (h:ZMod (k+1)))
    fun d _ => total safe hk hp hg _ R hc ht d
  rw [sum_comm] at he
  simp only [R,sum_sub_distrib,← mul_sum,sub_nonneg] at he
  have hd : (h:ZMod (k+1)) ∈ group k h f := distinguished hp (model_binary k h f) (model_anti hp f)
  have hu := sum_le_sum (s:=range g.M) fun j hj =>
    mul_le_mul_of_nonneg_left (hf j (mem_range.mp hj)) (hw j hj)
  rw [bound,sum_add_distrib]
  refine le_trans (add_le_add (le_refl _) (hu.trans he)) ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have := mem_range.mp hj
  rw [← read_sum hp,add_comm,← sum_erase_add _ _ hd]
  exact add_le_add (le_refl _) (exceptional_row safe hp (by omega) (adjusted g k j) rfl)

#print axioms lower

end Erdos176.Charges
