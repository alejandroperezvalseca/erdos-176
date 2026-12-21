import Erdos176.Smooth.Settings

/-! A minimum over error counts that can decrease by at most four at each trim. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

/-- A comparison row for the two columns at a common depth. -/
structure Row where
  p : ℕ
  j : ℕ
  b : ℤ
  g : ℤ
  r : ℤ
  mult : ℤ
  even : Bool

def Row.span (u : Row) : ℤ := u.p - 2 - 2*(u.j:ℤ)

def Row.score (u : Row) (t : ℤ) : ℤ :=
  let s := u.span
  (s-t)*((u.b - 16*(u.j:ℤ)*u.g)*(s+t) +
    4*u.g*(s*s+t*t-4*t-8*(u.j:ℤ)*u.j) + u.r)

def Row.due (u : Row) (m : ℤ) : ℤ :=
  if u.even then 2*(12*m+4*min (2*m) (u.p:ℤ)+4*min (4*m) (u.p:ℤ))
  else 2*m*(2*u.span-m)

def least (F : ℕ → ℤ) : ℕ → ℤ
  | 0 => F 0
  | n+1 => min (F (n+1)) (least F n)

/-- Force shared calls of the recursion at equal natural indices. -/
def key (F : ℕ → ℤ) : ℕ → ℤ
  | 0 => F 0
  | n+1 => F (n+1)

def Row.bend (u : Row) (t : ℤ) : ℤ :=
  -u.b+16*(u.j:ℤ)*u.g+4*u.g*(u.span+4-3*t)

def Row.small (u : Row) : ℤ := least (fun t => u.score t) (2*(2*u.j+2))

def Row.relax (u : Row) (m : ℕ) : ℤ :=
  let c := |u.span - (m:ℤ)|
  let L : ℤ := 2*(u.j:ℤ)+2
  if c < L then u.small
  else u.score c + min 0 (u.bend c) * min L (m:ℤ) * min L (m:ℤ)

def Row.entry (u : Row) (m : ℕ) : ℤ :=
  2*u.relax m-u.mult*u.due m

def path : List Row → ℕ → ℤ
  | [], _ => 0
  | u::us, m => u.entry m + least (fun l => key (path us) (m-l)) 4

def floorPath (us : List Row) (p : ℕ) : ℤ := least (key (path us)) p

def chain (w : ℕ → Row) (j : ℕ) : ℕ → List Row
  | 0 => []
  | n+1 => w j :: chain w (j+1) n

lemma key_apply (F : ℕ → ℤ) (m : ℕ) : key F m = F m := by
  cases m <;> rfl

lemma least_le (F : ℕ → ℤ) {m n : ℕ} (hm : m ≤ n) : least F n ≤ F m := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact le_rfl
  | succ n ih =>
    rw [least]
    by_cases h : m=n+1
    · exact h ▸ min_le_left _ _
    exact (min_le_right _ _).trans (ih (by omega))

lemma small_le (u : Row) (t : ℤ) (ht : |t| ≤ 2*(2*(u.j:ℤ)+2)) :
    u.small ≤ u.score |t| := by
  rw [← Int.natCast_natAbs] at ht
  have he := least_le (fun n => u.score n) (show t.natAbs ≤ 2*(2*u.j+2) by omega)
  simpa only [Row.small, Int.natCast_natAbs] using he

lemma quadratic (u : Row) (c z : ℤ) :
    u.score (c+z)+u.score (c-z) = 2*(u.score c+u.bend c*(z*z)) := by
  unfold Row.score Row.bend
  ring

lemma outside (u : Row) {c z l : ℤ} (hc : |z| ≤ |c|) (hl : |z| ≤ l) :
    2*(u.score |c| + min 0 (u.bend |c|)*l*l) ≤ u.score |c+z|+u.score |c-z| := by
  have he : u.score |c+z|+u.score |c-z| = 2*(u.score |c|+u.bend |c| *(z*z)) := by
    have hz := abs_le.mp hc
    rcases le_total 0 c with h|h
    · rw [abs_of_nonneg h] at hz
      rw [abs_of_nonneg h,abs_of_nonneg (by omega : 0 ≤ c+z),abs_of_nonneg (by omega : 0 ≤ c-z)]
      exact quadratic ..
    rw [abs_of_nonpos h] at hz
    rw [abs_of_nonpos h,abs_of_nonpos (by omega : c+z ≤ 0),abs_of_nonpos (by omega : c-z ≤ 0),
      show -(c+z) = -c-z by ring, show -(c-z) = -c+z by ring,add_comm]
    exact quadratic ..
  have hzl := abs_le.mp hl
  have hsq : z*z ≤ l*l := by
    nlinarith only [mul_nonneg (by omega : 0 ≤ l-z) (by omega : 0 ≤ l+z)]
  have he1 := mul_le_mul_of_nonpos_left hsq (min_le_left 0 (u.bend |c|))
  have he2 := mul_le_mul_of_nonneg_right (min_le_right 0 (u.bend |c|)) (mul_self_nonneg z)
  rw [he]
  linarith only [he1,he2]

lemma entry_le (u : Row) (m : ℕ) (z : ℤ)
    (hz : |z| ≤ 2*(u.j:ℤ)+2) (hm : |z| ≤ (m:ℤ)) :
    u.entry m ≤ u.score |u.span-m+z| + u.score |u.span-m-z| - u.mult*u.due m := by
  unfold Row.entry Row.relax
  dsimp only
  apply sub_le_sub _ le_rfl
  split
  · rename_i h
    rw [abs_lt] at h
    rw [abs_le] at hz
    rw [two_mul]
    exact add_le_add (small_le u _ (by rw [abs_le]; omega)) (small_le u _ (by rw [abs_le]; omega))
  exact outside u (by omega) (by omega)

theorem path_le (w : ℕ → Row) (m : ℕ → ℕ) (R : ℕ → ℤ)
    (hc : ∀ i<M, (w i).entry (m i) ≤ R i)
    (hm : ∀ i<M, m (i+1) ≤ m i ∧ m i ≤ m (i+1)+4) (n : ℕ) (hn : j+n=M) :
    (∑ i ∈ range j, R i)+path (chain w j n) (m j) ≤ ∑ i ∈ range M, R i := by
  induction n generalizing j with
  | zero => simp [chain,path,← hn]
  | succ n ih =>
    have hj : j<M := by omega
    obtain ⟨hl,hu⟩ := hm j hj
    have hr := ih (j:=j+1) (by omega)
    rw [sum_range_succ] at hr
    rw [chain,path]
    have he := least_le (fun l => key (path (chain w (j+1) n)) (m j-l))
      (show m j-m (j+1) ≤ 4 by omega)
    dsimp only at he
    rw [key_apply,show m j-(m j-m (j+1))=m (j+1) by omega] at he
    linarith only [hr,hc j hj,he]

theorem path_nonneg (w : ℕ → Row) (m : ℕ → ℕ) (R : ℕ → ℤ)
    (hc : ∀ i<M, (w i).entry (m i) ≤ R i)
    (hm : ∀ i<M, m (i+1) ≤ m i ∧ m i ≤ m (i+1)+4) (hp : m 0 ≤ k+1)
    (ht : 0 ≤ floorPath (chain w 0 M) (k+1)) : 0 ≤ ∑ i ∈ range M, R i := by
  have he := (ht.trans (least_le _ hp))
  rw [key_apply] at he
  simpa only [range_zero,sum_empty,zero_add] using
    le_trans (add_le_add_right he (∑ i ∈ range 0, R i))
      (path_le w m R hc hm M (zero_add _))

end Erdos176.Layers
