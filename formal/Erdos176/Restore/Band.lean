import Erdos176.Restore.Parameters
import Erdos176.Quartets.Cutoff

/-! Nine integer comparisons suffice, including two lower bounds at 241. -/
namespace Erdos176.Restore
open Finset Four Stability Cycle Center
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Interior Grid Trim Interlace
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

lemma test5 : ∀ i ∈ range 3,
    valid (164+5*i) 10 32 2450 5 (Smooth.price (164+5*i) 5) := by decide +kernel

lemma test7 : ∀ i ∈ range 2,
    valid (195+7*i) 10 35 2700 7 (Smooth.price (195+7*i) 7) := by decide +kernel

lemma divisor5 (safe : Safe (k^2) k f) (hk : 164 ≤ k) (hd : 5 ∣ k+1) : False := by
  by_cases hu : 176 ≤ k
  · exact Smooth.divisor5 safe hu hd
  have ht := test5 ((k-164)/5) (mem_range.mpr (by omega))
  rw [show 164+5*((k-164)/5)=k by omega] at ht
  exact apply_valid safe (by omega) ht
    (fun _ hj => Odd.strip_odd safe (by decide : 2≤5) (by decide) hd (by omega) (by omega))

lemma divisor7 (safe : Safe (k^2) k f) (hk : 195 ≤ k) (hd : 7 ∣ k+1) : False := by
  by_cases hu : 208 ≤ k
  · exact Smooth.divisor7 safe hu hd
  have ht := test7 ((k-195)/7) (mem_range.mpr (by omega))
  rw [show 195+7*((k-195)/7)=k by omega] at ht
  exact apply_valid safe (by omega) ht
    (fun _ hj => Odd.strip_odd safe (by decide : 2≤7) (by decide) hd (by omega) (by omega))

lemma even_test : ∀ i ∈ range 2,
    valid (231+4*i) 11 35 2800 (720*((231:ℤ)+4*i+1)) (Quartets.lower (231+4*i)) := by
  decide +kernel

lemma odd_moved : valid 241 11 35 2900 20 (secondPrice 241) := by decide +kernel

lemma odd_light : valid 241 11 35 2900 (18*((241:ℤ)+1)) (jointPrice 241) := by decide +kernel

lemma at241 (safe : Safe (241^2) 241 f) : False := by
  have hp : 241+1=2*121 := by decide
  have hh : 121%2=1 := by decide
  have hc : Nat.Coprime 3 (241+1) := by decide
  rcases le_total ((241:ℤ)+1) (2*imbalance (maincol 241 f)) with h0|h0
  · exact Diagonal.heavy safe (by decide) (by decide) hp hh hc h0
  rcases le_total ((241:ℤ)+1) (2*imbalance (second 241 121 f)) with h1|h1
  · exact apply_valid safe (by decide) odd_moved
      (fun _ hj => moved_rows safe (by decide) hp hh hc h1 hj)
  exact apply_valid safe (by decide) odd_light
    (fun _ hj => light_price safe (by decide) hp hh hj h0 h1)

theorem one (safe : Safe (k^2) k f) (hk : 226 ≤ k) (hm : k%4=1) : False := by
  by_cases hb : 242 ≤ k
  · exact Interlace.one safe hb hm
  have hi : k=229 ∨ k=233 ∨ k=237 ∨ k=241 := by omega
  rcases hi with rfl|rfl|rfl|rfl
  · exact divisor5 safe (by decide) (by decide)
  · exact Mirror.divisor3 safe (by decide) (by decide)
  · exact divisor7 safe (by decide) (by decide)
  · exact at241 safe

theorem three (safe : Safe (k^2) k f) (hk : 226 ≤ k) (hm : k%4=3) : False := by
  by_cases hb : 242 ≤ k
  · exact Quartets.three safe hb hm
  by_cases hd : 3 ∣ k+1
  · exact Mirror.divisor3 safe (by omega) hd
  have hl : 231 ≤ k := by
    by_contra! h
    obtain rfl : k=227 := by omega
    exact hd (by decide)
  have hu : k < 239 := by
    by_contra! h
    obtain rfl : k=239 := by omega
    exact hd (by decide)
  have ht := even_test ((k-231)/4) (mem_range.mpr (by omega))
  rw [show 231+4*((k-231)/4)=k by omega,
    show (231:ℤ)+4*((k-231)/4:ℕ)+1=(k:ℤ)+1 by omega] at ht
  exact apply_valid safe (by omega) ht
    (fun _ hj => Quartets.even_price safe (by omega) (h:=(k+1)/2) (by omega) (by omega) hj)

#print axioms one
#print axioms three

end Erdos176.Restore
