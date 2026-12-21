import Erdos176.Linear.Blocks
import Mathlib.Data.Int.GCD

/-! Cyclic estimates valid for both moduli k and k+1. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def totals (k p : ℕ) [NeZero p] (f : ℕ → ℤ) (b : ZMod p) := ap k f b.val p

lemma orbit_step {g : ℕ} (hp : r*g=p) (F : ZMod p → ℤ) (b : ZMod p) :
    (∑ i ∈ range r, F (b+g+i*(g:ZMod p))) =
    ∑ i ∈ range r, F (b+i*(g:ZMod p)) := by
  let T (i : ℕ) := F (b+i*(g:ZMod p))
  have edge : (r:ZMod p)*g = 0 := by rw [← Nat.cast_mul,hp,ZMod.natCast_self]
  have h := sum_range_succ' T r
  rw [sum_range_succ] at h
  have he : T r=T 0 := by simp only [T,edge,Nat.cast_zero,zero_mul]
  rw [he] at h
  have hi (i : ℕ) : F (b+g+i*(g:ZMod p)) = T (i+1) := by
    unfold T
    push_cast
    congr 1
    ring
  simpa only [hi] using (add_right_cancel h).symm

lemma orbit_base {g : ℕ} (hp : r*g=p) (F : ZMod p → ℤ)
    (b : ZMod p) (t : ℕ) :
    (∑ i ∈ range r, F ((b+t*(g:ZMod p))+i*g)) =
    ∑ i ∈ range r, F (b+i*(g:ZMod p)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show b+↑(t+1)*(g:ZMod p) = b+t*g+g by push_cast;ring,orbit_step hp]
    exact ih

variable [NeZero p]

lemma orbit_bound (safe : Safe (size k) k f) (hk : 4 ≤ k) (hlp : p ≤ k+1)
    {g : ℕ} (hr : 2 ≤ r) (hg : 0 < g) (hp : r*g=p) (b : ZMod p) :
    |∑ i ∈ range r, totals k p f (b+i*(g:ZMod p))| ≤ 5*(r:ℤ) := by
  let a := b.val % g
  have ha : a<g := Nat.mod_lt _ hg
  have hy : (a:ZMod p)+(b.val/g:ℕ)*(g:ZMod p)=b := by
    rw [← Nat.cast_mul,← Nat.cast_add]
    unfold a
    rw [Nat.mul_comm, Nat.mod_add_div]
    exact ZMod.natCast_zmod_val b
  have he := orbit_base hp (totals k p f) (a:ZMod p) (b.val/g)
  rw [hy] at he
  rw [he,mul_comm (5:ℤ)]
  refine le_trans (le_of_eq ?_) (columns safe hk hg ha hr hp hlp)
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [← Nat.cast_mul,← Nat.cast_add]
  have hc := Nat.mul_le_mul_right g (show i+1 ≤ r by exact mem_range.mp hi)
  rw [Nat.succ_mul,hp] at hc
  rw [totals,val_cast _ (by omega)]

def full (k p : ℕ) [NeZero p] (f : ℕ → ℤ) (s b : ZMod p) : ℤ :=
  ∑ d : ZMod p, totals k p f (b+s*d)

lemma full_move (s b t : ZMod p) :
    full k p f s (b+s*t) = full k p f s b := by
  unfold full
  refine Fintype.sum_equiv (Equiv.addLeft t) _ _ ?_
  intro d
  change totals k p f ((b+s*t)+s*d) = totals k p f (b+s*(t+d))
  rw [mul_add,add_assoc]

lemma full_bound (safe : Safe (size k) k f) (hk : 4 ≤ k) (hlp : p ≤ k+1)
    {s : ZMod p} (hn : s ≠ 0) (b : ZMod p) :
    |full k p f s b| ≤ 5*(p:ℤ) := by
  let g := Nat.gcd s.val (p)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos p)
  have hs : 0 < s.val := Nat.pos_of_ne_zero (fun he => hn (by
    rw [← ZMod.natCast_zmod_val s,he,Nat.cast_zero]))
  have hl : g < p := lt_of_le_of_lt (Nat.gcd_le_left _ hs) (ZMod.val_lt s)
  obtain ⟨r,hp⟩ := Nat.gcd_dvd_right s.val (p)
  have hrp : r*g = p := (Nat.mul_comm r _).trans hp.symm
  have hr : 2 ≤ r := by
    by_contra! h
    have hv : r=0 ∨ r=1 := by omega
    rcases hv with rfl|rfl <;> simp only [zero_mul,one_mul] at hrp <;> omega
  have hu : (g:ZMod p) = s*(Nat.gcdA s.val (p):ZMod p) := by
    have hu := congrArg (fun z : ℤ => (z:ZMod p)) (Nat.gcd_eq_gcd_ab s.val (p))
    simpa only [g,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
      ZMod.natCast_self,zero_mul,add_zero] using hu
  have move (i : ℕ) : full k p f s (b+i*(g:ZMod p)) = full k p f s b := by
    rw [hu,mul_left_comm]
    exact full_move _ _ _
  have hc : (r:ℤ) * full k p f s b =
      ∑ d : ZMod p, ∑ i ∈ range r, totals k p f ((b+s*d)+i*(g:ZMod p)) := by
    rw [sum_comm]
    have eq (i : ℕ) (d : ZMod p) : (b+s*d)+i*(g:ZMod p) = b+i*g+s*d := by ring
    simp only [eq]
    change (r:ℤ)*full k p f s b = ∑ i ∈ range r, full k p f s (b+i*g)
    simp only [move,sum_const,card_range,nsmul_eq_mul]
  have hw := sum_le_sum (s:=univ) (fun d _ => orbit_bound safe hk hlp hr hg hrp (b+s*d))
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hw
  have hx := (abs_sum_le_sum_abs _ _).trans hw
  rw [← hc,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℤ) r)] at hx
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < r by omega)
  linarith only [hx]

end Erdos176.Linear
