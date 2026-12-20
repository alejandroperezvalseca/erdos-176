import Erdos176.Cycle.Paths

/-! Three shifts of a (k+1)-term window force the first four signs on a clean path. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

variable {i j : ℕ}

lemma path_safe (safe : Safe (k^2) k f) (hn : i≠j) (t : ℕ)
    (ha : 0 ≤ pos k i j t ∧ pos k i j t < ((k:ℤ)-1)*(k+1))
    (hb : 0 ≤ pos k i j (t+(k-1)) ∧ pos k i j (t+(k-1)) < ((k:ℤ)-1)*(k+1)) :
    |ap k (path k f i j) t 1| ≤ 1 := by
  have he (r : ℕ) : pos k i j (t+r) = pos k i j t+(r:ℤ)*(i-j:ℤ) := by
    unfold pos
    rw [Nat.cast_add]; ring
  rw [he] at hb
  have hx : ((k:ℤ)-1)*(k+1) < (k:ℤ)^2 := by linarith
  have hu := signed_small safe (pos k i j t) ((i:ℤ)-j) (by omega) ha.1
    (by omega) hb.1 (by omega)
  simpa only [ap,path,mul_one,he] using hu

lemma at_one (safe : Safe (k^2) k f) (ho : k%2=1) (hi : i<k) (hj : j<k) (hn : i≠j) :
    sign (ap k (path k f i j) 1 1) := by
  have hh := abs_le.mp (path_safe safe hn 1 (pos_middle hi hj hn (by omega) (by omega))
    (pos_middle hi hj hn (by omega) (by omega)))
  have he : Period.Signs (path k f i j) := fun _ => safe.sign _
  have hx := Period.sum_parity he k 1 1
  unfold sign
  omega

lemma sum_symmetric (k : ℕ) (f : ℕ → ℤ) (i j : ℕ) :
    ap k (path k f i j) 1 1 = ap k (path k f j i) 1 1 := by
  unfold ap
  rw [reverse_sum]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  simp only [path,mul_one]
  rw [pos_back i j _ (by omega),show k+1-(1+(k-1-t))=1+t by omega]

lemma path_end (k : ℕ) (f : ℕ → ℤ) (i j : ℕ) : path k f i j (k+1)=f (i*(k+1)) := by
  have hh : pos k i j (k+1) = ((i*(k+1):ℕ):ℤ) := by
    rw [pos_end]
    push_cast
    ring
  unfold path
  rw [hh,Int.toNat_natCast]

lemma next_one (F : ℕ → ℤ) (hf : Period.Signs F) (t : ℕ)
    (hs : ap k F t 1 = F (t+k)) (hu : |ap k F (t+1) 1| ≤ 1) :
    F t = ap k F t 1 ∧ ap k F (t+1) 1 = ap k F t 1 := by
  have ee := Period.step_move k t 1 F
  rw [mul_one] at ee
  rw [abs_le] at hu
  rcases hf t with h|h <;> rcases hf (t+k) with g|g <;> omega

lemma forced_prefix (safe : Safe (k^2) k f) (hk : 5 ≤ k)
    (hi : deep k i) (hj : j<k) (hn : i≠j)
    (hs : ap k (path k f i j) 1 1 = f (i*(k+1)))
    (L : ℕ) (hl : L ≤ 4)
    (clean : ∀ t, 1 ≤ t → t < L → path k f i j t = path k f i j (k+1+t)) :
    ∀ t, 1 ≤ t → t ≤ L → path k f i j t = f (i*(k+1)) := by
  let F := path k f i j
  have hi' : i<k := by unfold deep at hi; omega
  have hf : Period.Signs F := fun _ => safe.sign _
  have hstep (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 4) :
      |ap k F (t+1) 1| ≤ 1 := by
    apply path_safe safe hn
    · exact pos_middle hi' hj hn (by omega) (by omega)
    · rw [show t+1+(k-1)=k+1+(t-1) by omega]
      exact pos_forward hi hj (by omega)
  have he (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ L) :
      ap k F t 1 = f (i*(k+1)) ∧ F (t+k) = f (i*(k+1)) := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h : t=0
      · subst t
        exact ⟨hs, by rw [show 0+1+k=k+1 by omega]; exact path_end _ _ _ _⟩
      have hh := ih (by omega) (by omega)
      have hmove := next_one F hf t (hh.1.trans hh.2.symm) (hstep t (by omega) (by omega))
      have ht1 : F t=F (t+1+k) := by
        rw [show t+1+k=k+1+t by omega]
        exact clean t (by omega) (by omega)
      exact ⟨hmove.2.trans hh.1,ht1.symm.trans (hmove.1.trans hh.1)⟩
  intro t ht hu
  have hh := he t ht hu
  exact (next_one F hf t (hh.1.trans hh.2.symm) (hstep t ht (by omega))).1.trans hh.1

lemma forced_run (safe : Safe (k^2) k f) (hk : 5 ≤ k)
    (hi : deep k i) (hj : j<k) (hn : i≠j)
    (hs : ap k (path k f i j) 1 1 = f (i*(k+1)))
    (clean : ∀ t, 1 ≤ t → t ≤ 3 → path k f i j t = path k f i j (k+1+t)) :
    ∀ t, 1 ≤ t → t ≤ 4 → path k f i j t = f (i*(k+1)) :=
  forced_prefix safe hk hi hj hn hs 4 (by decide) fun t ht hu => clean t ht (by omega)

end Erdos176.Cycle
