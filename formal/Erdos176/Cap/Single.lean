import Erdos176.Cap.Price

/-! For a fixed step residue only the two corresponding columns can be charged. -/
namespace Erdos176.Cap
open Finset Four Stability Cycle Grid
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable {d : ZMod (k+1)} {w : ZMod (k+1) → ℤ}

lemma one_column (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (d : ZMod (k+1)) :
    expenditure k w f {d} = misses k w f d.val := by
  rw [expenditure,sum_filter,blocks]
  unfold misses
  apply sum_congr rfl
  intro r _
  have hx (b : ℕ) : ((r*(k+1)+b:ℕ):ZMod (k+1)) = (b:ZMod (k+1)) := by
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]
  simp only [hx,mem_singleton]
  rw [sum_eq_single d.val]
  · simp
  · intro b hb hne
    have hh : (b:ZMod (k+1)) ≠ d := by
      intro he
      have hh := congrArg ZMod.val he
      rw [val_cast b (mem_range.mp hb)] at hh
      exact hne hh
    exact if_neg hh
  · intro hn
    exact (hn (mem_range.mpr (ZMod.val_lt d))).elim

def fee (k : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) (i j : ℕ) :=
  if Grid.diff k i j=d then turn k f i j+4*margin k i else 0

def fees (k : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  ∑ i ∈ range k, ∑ j ∈ range k, fee k f d i j

def countStep (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  Grid.square k (failed w (maincol k f) {d})

lemma fee_one (safe : Safe (k^2) k f) (hk : 5 ≤ k)
    (hd : d ∈ initial w) (i j : ℕ) (hi : i<k) (hj : j<k) :
    4*failed w (maincol k f) {d} i j ≤
      4*(role k w f {d} 1 (fun _ => true) i j + role k w f {d} 2 (fun _ => false) i j) +
      fee k f d i j := by
  by_cases hh : Grid.diff k i j=d
  · have hm : Grid.diff k i j ∈ initial w := hh.symm ▸ hd
    have he := failure_estimate (w:=w) safe hk hi hj _ (cost_pos w f i j).1
      (initial w) (fun ha hs => fails_early safe hk ha hj hs)
    simp only [failed,shortCost,role,if_pos hm,show (i:ZMod (k+1))-j ∈ initial w from hm,
      if_true] at he
    have hh' : (i:ZMod (k+1))-j=d := hh
    simp only [failed,mem_singleton,role,hh,hh',if_true,fee]
    linarith only [he]
  · have hh' : (i:ZMod (k+1))-j≠d := hh
    simp [failed,fee,role,hh,hh']

lemma one_charge (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hd : d ∈ initial w) :
    4*countStep k w f d ≤
      4*(misses k w f d.val+misses k w f (step2 d).val)+fees k f d := by
  have hh := sum_le_sum (s:=range k) (fun i hi => sum_le_sum (s:=range k) (fun j hj =>
    fee_one safe hk hd i j (mem_range.mp hi) (mem_range.mp hj)))
  have he (t : ℕ) : Set.InjOn (mult (k+1) t) (↑({d} : Finset (ZMod (k+1)))) := by
    intro x hx y hy _
    simp only [mem_coe,mem_singleton] at hx hy
    exact hx.trans hy.symm
  have h1 := role_limit w f {d} 1 (fun _ => true) hk (by intro;simp [valid]) (he _)
  have h2 := role_limit w f {d} 2 (fun _ => false) hk (by intro;simp [valid]) (he _)
  rw [times_one,image_singleton,id_eq,one_column] at h1
  rw [times_two,image_singleton,one_column] at h2
  simp only [← mul_sum,sum_add_distrib] at hh
  unfold countStep Grid.square fees
  linarith only [hh,h1,h2]


end Erdos176.Cap
