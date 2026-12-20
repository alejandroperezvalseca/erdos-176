import Erdos176.Cycle.Clean

/-! Every pair of opposite signs in the main column is accounted for in one orientation. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

def margin (k i : ℕ) : ℤ := (if i<3 then 1 else 0) + (if i<k-3 then 0 else 1)

lemma margin_nonneg (k i : ℕ) : 0 ≤ margin k i := by
  unfold margin
  split <;> split <;> omega

lemma sum_margin (hk : 3 ≤ k) :
    (∑ i ∈ range k, ∑ _ ∈ range k, margin k i) = 6*(k:ℤ) := by
  have he (r : ℕ) (hr : r ≤ k) :
      (∑ i ∈ range k, (if i<r then (1:ℤ) else 0))=r := by
    have hh : (range k).filter (fun i => i<r) = range r := by
      ext
      simp only [mem_filter,mem_range]
      omega
    rw [sum_boole,hh,card_range]
  have hx (i : ℕ) : margin k i =
      (if i<3 then (1:ℤ) else 0) + 1 - (if i<k-3 then (1:ℤ) else 0) := by
    unfold margin
    split <;> split <;> omega
  simp only [sum_const,card_range,nsmul_eq_mul,← mul_sum]
  simp_rw [hx]
  rw [sum_sub_distrib,sum_add_distrib,he _ hk,he _ (Nat.sub_le _ _),
    sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hk]
  push_cast
  ring

def maincol (k : ℕ) (f : ℕ → ℤ) (i : ZMod (k+1)) := f (i.val*(k+1))

def cover (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (i j : ℕ) :=
  hit w (maincol k f) i j + bad k w f i j + margin k i

lemma cover_pos (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (i j : ℕ) :
    0 ≤ cover k w f i j :=
  add_nonneg (add_nonneg (hit_nonneg _ _ _ _) (bad_nonneg _ _ _ _)) (margin_nonneg _ _)

lemma oriented (safe : Safe (k^2) k f) (hk : 5 ≤ k)
    (w : ZMod (k+1) → ℤ) (i j : ℕ) (hi : i<k) (hj : j<k)
    (hne : f (i*(k+1)) ≠ f (j*(k+1)))
    (hs : ap k (path k f i j) 1 1 = f (i*(k+1))) : 1 ≤ cover k w f i j := by
  have h0 := hit_nonneg w (maincol k f) i j
  have h1 := bad_nonneg w f i j
  have h2 := margin_nonneg k i
  unfold cover
  by_cases hd : deep k i
  · by_cases hb : bad k w f i j = 0
    · have hne' : i≠j := by intro h; exact hne (by rw [h])
      obtain ⟨hp,he⟩ := clean_run safe hk ⟨hd,hne'⟩ hj hs hb
      rw [hit,if_pos hp,direction,maincol,val_cast i (by omega),if_pos he.symm,
        maincol,val_cast j (by omega),gap,if_neg hne]
      omega
    · omega
  · have hh : 1 ≤ margin k i := by
      unfold deep at hd
      unfold margin
      split <;> split <;> omega
    omega

lemma paired_cover (safe : Safe (k^2) k f) (hk : 5 ≤ k) (ho : k%2=1)
    (w : ZMod (k+1) → ℤ) (i j : ℕ) (hi : i<k) (hj : j<k) :
    gap (f (i*(k+1))) (f (j*(k+1))) ≤ cover k w f i j+cover k w f j i := by
  have h1 := cover_pos w f i j
  have h2 := cover_pos w f j i
  unfold gap
  split
  · omega
  · rename_i hne
    have hn : i≠j := by intro h; exact hne (by rw [h])
    have hs := at_one safe ho hi hj hn
    have hx : ap k (path k f i j) 1 1 = f (i*(k+1)) ∨
        ap k (path k f j i) 1 1 = f (j*(k+1)) := by
      rw [← sum_symmetric k f i j]
      have := safe.sign (i*(k+1))
      have := safe.sign (j*(k+1))
      unfold sign at hs
      omega
    rcases hx with hh|hh
    · have := oriented safe hk w i j hi hj hne hh
      omega
    · have := oriented safe hk w j i hj hi (Ne.symm hne) hh
      omega

end Erdos176.Cycle
