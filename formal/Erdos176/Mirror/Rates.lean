import Erdos176.Mirror.Compare

/-! Seven independent calculations. -/
namespace Erdos176.Mirror
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 850000
open Interior
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

lemma even_half (safe : Safe (k^2) k f) (hk : 386 ≤ k) (hp : k+1=2*h)
    (hh : h%2=0) : False := by
  exact Mirror.by_strip (L:=10) (M:=17) (t:=30) (A:=55) (d:=8) (r:=1) (a:=fun j => 42+16*((2-j:ℕ):ℤ)) (b:=16) (c:=0)
    safe (by decide) hk (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by intro j;dsimp only;omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ hj => Trim.even_rows safe (by omega) hp hh hj) (by decide)

lemma light_case (safe : Safe (k^2) k f) (hk : 430 ≤ k) (hp : k+1=2*h)
    (hh : Interior.low k h f) : False := by
  exact Mirror.by_strip (L:=11) (M:=17) (t:=31) (A:=66) (d:=9) (r:=1) (a:=fun j => 45+18*((2-j:ℕ):ℤ)) (b:=18) (c:=9)
    safe (by decide) hk (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by intro j;dsimp only;omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ hj => Trim.light_rows safe (by omega) hp hh hj) (by decide)

lemma heavy_case (safe : Safe (k^2) k f) (hk : 395 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hc : Nat.Coprime 3 (k+1)) (hl : Trim.tilted k f) : False := by
  exact Mirror.by_strip (L:=11) (M:=14) (t:=33) (A:=66) (d:=60) (r:=9) (a:=fun _ => 620) (b:=200) (c:=0)
    safe (by decide) hk (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by intro;dsimp only;decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ hj => Trim.heavy_rows safe (by omega) hp hh hc hl hj) (by decide)

lemma divisor3 (safe : Safe (k^2) k f) (hk : 149 ≤ k) (hd : 3 ∣ k+1) : False := by
  exact Mirror.by_divisor (L:=6) (M:=11) (t:=23) (A:=21) safe (by decide) (by decide) hd (by decide)
    hk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma divisor5 (safe : Safe (k^2) k f) (hk : 215 ≤ k) (hd : 5 ∣ k+1) : False := by
  exact Mirror.by_divisor (L:=8) (M:=13) (t:=26) (A:=36) safe (by decide) (by decide) hd (by decide)
    hk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma divisor7 (safe : Safe (k^2) k f) (hk : 281 ≤ k) (hd : 7 ∣ k+1) : False := by
  exact Mirror.by_divisor (L:=9) (M:=14) (t:=29) (A:=45) safe (by decide) (by decide) hd (by decide)
    hk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma divisor11 (safe : Safe (k^2) k f) (hk : 420 ≤ k) (hd : 11 ∣ k+1) : False := by
  exact Mirror.by_divisor (L:=10) (M:=16) (t:=32) (A:=55) safe (by decide) (by decide) hd (by decide)
    hk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


end Erdos176.Mirror
