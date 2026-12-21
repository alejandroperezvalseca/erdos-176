import Erdos176.Orbit.Zero

/-! The deleted quartet costs at most four times the period in cyclic changes. -/
namespace Erdos176.Orbit
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000
open Quartets Distinguished
variable {u : ZMod (k+1)}

def subtotal (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  single ((k:ℤ)+1) (remCount k h j f d) +
  shared ((k:ℤ)+1) (remCount k h j f (step2 d)) +
  12*lossBoth k h (buffer j) j f d

def reduced (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  subtotal k h j f d + if d=(h:ZMod (k+1)) then 24*((k:ℤ)+1) else 0

lemma subtotal_ge (hf : Period.Signs f) (h j : ℕ) (d : ZMod (k+1)) :
    0 ≤ subtotal k h j f d := by
  have hx := rem_ge f h j d
  have hy := rem_ge f h j (step2 d)
  have he := loss_pos hf h (buffer j) j d
  unfold subtotal Quartets.single shared
  omega

lemma ordinary (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1))
    (hn : d≠(h:ZMod (k+1))) (hm : step2 d≠0) (ht : step2 (step2 d)≠0) :
    reduced k h j f d = bill k h j f d := by
  simp only [reduced,subtotal,Quartets.bill,remCount,if_neg hn,if_neg hm,if_neg ht,add_zero]

lemma joint (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (j : ℕ)
    (hu : u+u=(h:ZMod (k+1))) (hd : d ∈ initial (model k h f))
    (he : d+u ∈ initial (model k h f)) :
    6*Quartets.around (combined k h f) u h d ≤ reduced k h j f d + reduced k h j f (d+u) := by
  by_cases hs : d=(h:ZMod (k+1)) ∨ d+u=(h:ZMod (k+1))
  · have hx := zero_sum hp hu (show binary (maincol k f) from fun _ => safe.sign _) hs
    have hy := zero_sum hp hu (second_binary safe.sign k h) hs
    have ha := subtotal_ge safe.sign h j d
    have hb := subtotal_ge safe.sign h j (d+u)
    unfold reduced
    simp only [Quartets.around,combined] at hx hy ⊢
    rcases hs with hs|hs <;> rw [if_pos hs] <;> split_ifs <;> omega
  obtain ⟨hn,hm⟩ := not_or.mp hs
  obtain ⟨h0,h1,h2,h3⟩ := double_case hp hu hd he hn hm
  rw [ordinary _ _ _ _ _ hn h0 h2,ordinary _ _ _ _ _ hm h1 h3]
  exact Quartets.adjacent safe hk hp j hu hd he

lemma remaining (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hh : h%2=0) (j : ℕ) :
    6*(((k:ℤ)+1)^2-4)-24*((k:ℤ)+1) ≤ ∑ d ∈ initial (model k h f), subtotal k h j f d := by
  let u := ((h/2:ℕ):ZMod (k+1))
  have hu : u+u=(h:ZMod (k+1)) := by
    unfold u
    rw [← Nat.cast_add,show h/2+h/2=h by omega]
  have hx := from_adjacent hp hu (model_binary k h f) (model_anti hp f)
    (fun _ hd he => joint safe hk hp j hu hd he)
  have he := large_total safe (by omega)
  have hh' := second_total safe (by omega) hp
  have hd := distinguished hp (model_binary k h f) (model_anti hp f)
  simp only [combined,reduced,sum_add_distrib,sum_ite_eq',if_pos hd] at hx
  unfold amount at he hh'
  linarith only [hx,he,hh']

end Erdos176.Orbit
