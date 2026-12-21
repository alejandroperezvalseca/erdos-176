import Erdos176.Center.Periodic
import Erdos176.Stability.Blocks
import Mathlib.Data.Int.GCD

/-! A multiple of a nonzero residue runs across a proper system of interlaced columns. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

abbrev Circle (k : ℕ) := ZMod (k+1)

def V (k : ℕ) (f : ℕ → ℤ) (b : Circle k) : ℤ :=
  Center.column k 0 f b.val

lemma V_bound (hs : Period.Signs f) (hk : 1 ≤ k) (b : Circle k) :
    |V k f b| ≤ (k:ℤ)-1 := by
  have hh := column_bound hs k 0 b.val
  unfold V
  exact hh.trans (by unfold height;omega)

lemma V_col (f : ℕ → ℤ) {b : ℕ} (hb : b<k+1) :
    V k f b = ap (k-1) f b (k+1) := by
  rw [V,ZMod.val_natCast_of_lt hb]
  simp only [Center.column,height,mul_zero,tsub_zero,ap]
  apply sum_congr rfl
  intro t _
  have he : Center.cell k 0 b t=((b+t*(k+1):ℕ):ℤ) := by unfold Center.cell;push_cast;ring
  rw [atIdx,he,Int.toNat_natCast]

lemma orbit_step {g : ℕ} (hp : r*g=k+1) (F : Circle k → ℤ) (b : Circle k) :
    (∑ i ∈ range r, F (b+g+i*(g:Circle k))) =
    ∑ i ∈ range r, F (b+i*(g:Circle k)) := by
  let T (i : ℕ) := F (b+i*(g:Circle k))
  have edge : (r:Circle k)*g = 0 := by rw [← Nat.cast_mul,hp,ZMod.natCast_self]
  have h := sum_range_succ' T r
  rw [sum_range_succ] at h
  have he : T r=T 0 := by simp only [T,edge,Nat.cast_zero,zero_mul]
  rw [he] at h
  have hi (i : ℕ) : F (b+g+i*(g:Circle k)) = T (i+1) := by
    unfold T
    push_cast
    congr 1
    ring
  simpa only [hi] using (add_right_cancel h).symm

lemma orbit_base {g : ℕ} (hp : r*g=k+1) (F : Circle k → ℤ)
    (b : Circle k) (t : ℕ) :
    (∑ i ∈ range r, F ((b+t*(g:Circle k))+i*g)) =
    ∑ i ∈ range r, F (b+i*(g:Circle k)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show b+↑(t+1)*(g:Circle k) = b+t*g+g by push_cast;ring,orbit_step hp]
    exact ih

lemma orbit_bound (safe : Safe (k^2) k f) (hk : 2 ≤ k)
    {g : ℕ} (hr : 2 ≤ r) (hg : 0 < g) (hp : r*g=k+1) (b : Circle k) :
    |∑ i ∈ range r, V k f (b+i*(g:Circle k))| ≤ 2*(r:ℤ) := by
  let a := b.val % g
  have ha : a<g := Nat.mod_lt _ hg
  have hy : (a:Circle k)+(b.val/g:ℕ)*(g:Circle k)=b := by
    rw [← Nat.cast_mul,← Nat.cast_add]
    unfold a
    rw [Nat.mul_comm, Nat.mod_add_div]
    exact ZMod.natCast_zmod_val b
  have he := orbit_base hp (V k f) (a:Circle k) (b.val/g)
  rw [hy] at he
  rw [he,mul_comm (2:ℤ)]
  refine le_trans (le_of_eq ?_) (interlaced safe hk r g a hr hg hp ha)
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [← Nat.cast_mul,← Nat.cast_add]
  have hc := Nat.mul_le_mul_right g (show i+1 ≤ r by exact mem_range.mp hi)
  rw [Nat.succ_mul,hp] at hc
  exact V_col f (by omega)

def full (k : ℕ) (f : ℕ → ℤ) (s b : Circle k) : ℤ :=
  ∑ d : Circle k, V k f (b+s*d)

lemma full_move (s b t : Circle k) :
    full k f s (b+s*t) = full k f s b := by
  unfold full
  refine Fintype.sum_equiv (Equiv.addLeft t) _ _ ?_
  intro d
  change V k f ((b+s*t)+s*d) = V k f (b+s*(t+d))
  rw [mul_add,add_assoc]

lemma full_bound (safe : Safe (k^2) k f) (hk : 2 ≤ k)
    {s : Circle k} (hn : s ≠ 0) (b : Circle k) :
    |full k f s b| ≤ 2*((k:ℤ)+1) := by
  let g := Nat.gcd s.val (k+1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hs : 0 < s.val := Nat.pos_of_ne_zero (fun he => hn (by
    rw [← ZMod.natCast_zmod_val s,he,Nat.cast_zero]))
  have hl : g < k+1 := lt_of_le_of_lt (Nat.gcd_le_left _ hs) (ZMod.val_lt s)
  obtain ⟨r,hp⟩ := Nat.gcd_dvd_right s.val (k+1)
  have hrp : r*g = k+1 := (Nat.mul_comm r _).trans hp.symm
  have hr : 2 ≤ r := by
    by_contra! h
    have hv : r=0 ∨ r=1 := by omega
    rcases hv with rfl|rfl <;> simp only [zero_mul,one_mul] at hrp <;> omega
  have hu : (g:Circle k) = s*(Nat.gcdA s.val (k+1):Circle k) := by
    have hu := congrArg (fun z : ℤ => (z:Circle k)) (Nat.gcd_eq_gcd_ab s.val (k+1))
    simpa only [g,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
      ZMod.natCast_self,zero_mul,add_zero] using hu
  have move (i : ℕ) : full k f s (b+i*(g:Circle k)) = full k f s b := by
    rw [hu,mul_left_comm]
    exact full_move _ _ _
  have hc : (r:ℤ) * full k f s b =
      ∑ d : Circle k, ∑ i ∈ range r, V k f ((b+s*d)+i*(g:Circle k)) := by
    rw [sum_comm]
    have eq (i : ℕ) (d : Circle k) : (b+s*d)+i*(g:Circle k) = b+i*g+s*d := by ring
    simp only [eq]
    change (r:ℤ)*full k f s b = ∑ i ∈ range r, full k f s (b+i*g)
    simp only [move,sum_const,card_range,nsmul_eq_mul]
  have hw := sum_le_sum (s:=univ) (fun d _ => orbit_bound safe hk hr hg hrp (b+s*d))
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hw
  push_cast at hw
  have hx := (abs_sum_le_sum_abs _ _).trans hw
  rw [← hc,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℤ) r)] at hx
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < r by omega)
  linarith only [hx]

end Erdos176.Smooth
