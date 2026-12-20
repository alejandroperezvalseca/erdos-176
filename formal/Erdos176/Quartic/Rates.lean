import Erdos176.Quartic.Piecewise

/-! The two exact quadrature identities for a single pair of slots. -/
namespace Erdos176.Quartic
open Finset

set_option maxHeartbeats 1500000

def raw (n a b : ℚ) := a*b*(n^2+(n-a)*(n-b))

def rate (n h r i a b : ℚ) :=
  (i+r)*b*(n^2+(n-b)*(n-2*a)) + (h-i)*a*(n^2+(n-a)*(n-2*b))

lemma raw_drop (n h r i a b u v : ℚ) :
    raw n (a-(i+r)*u) (b-(h-i)*u) - raw n (a-(i+r)*v) (b-(h-i)*v) =
      quad u v (fun t => rate n h r i (a-(i+r)*t) (b-(h-i)*t)) := by
  unfold raw rate quad
  ring

lemma rate_drop (n h r i a b u v : ℚ) :
    rate n h r i (a-i*u) (b-(h-i+r)*u) - rate n h r i (a-i*v) (b-(h-i+r)*v) =
      quad u v (fun t => mixed n (h+r) r i (a-i*t) (b-(h-i+r)*t)) := by
  unfold rate mixed quad
  ring

lemma raw_change (n h r i a b u v : ℚ) (hi : 0 ≤ i) (hj : i ≤ h)
    (hr : 0 ≤ r) (huv : u < v)
    (hc : u < a/(i+r) → v ≤ a/(i+r)) (hc' : u < b/(h-i) → v ≤ b/(h-i)) :
    clipped (raw n) (a-(i+r)*u) (b-(h-i)*u) -
      clipped (raw n) (a-(i+r)*v) (b-(h-i)*v) =
    quad u v (fun t => clipped (rate n h r i) (a-(i+r)*t) (b-(h-i)*t)) := by
  rcases clip_drop (raw n) (rate n h r i) a b (i+r) (h-i) u v
    (by linarith) (by linarith) huv hc hc' (raw_drop n h r i a b u v) with e|⟨x,y,_,_,_,_,e,f⟩
  · exact e
  · rcases e with rfl|rfl <;> simpa [raw] using f

lemma rate_change (n h r i a b u v : ℚ) (hi : 0 ≤ i) (hj : i ≤ h)
    (hr : 0 ≤ r) (huv : u < v)
    (hv : 0 ≤ v) (hab : a+b ≤ n)
    (hc : u < a/i → v ≤ a/i) (hc' : u < b/(h-i+r) → v ≤ b/(h-i+r)) :
    quad u v (fun t => clipped (mixed n (h+r) r i) (a-i*t) (b-(h-i+r)*t)) ≤
      clipped (rate n h r i) (a-i*u) (b-(h-i+r)*u) -
      clipped (rate n h r i) (a-i*v) (b-(h-i+r)*v) := by
  rcases clip_drop (rate n h r i) (mixed n (h+r) r i) a b i (h-i+r) u v
    hi (by linarith) huv hc hc' (rate_drop n h r i a b u v) with e|⟨x,y,ex,ey,hx,hy,e,f⟩
  · exact e.ge
  rw [f]
  apply le_add_of_nonneg_right
  have hh : 0 ≤ h-i := sub_nonneg.mpr hj
  have hsum : x+y ≤ n := by
    linarith only [ex,ey,hab,mul_nonneg hi hv,mul_nonneg (add_nonneg hh hr) hv]
  rcases e with rfl|rfl
  · rw [rate]
    simp only [mul_zero,zero_mul,sub_zero,add_zero]
    have h1 : 0 ≤ n-y := by linarith
    have hn : 0 ≤ n := by linarith
    positivity
  · rw [rate]
    simp only [mul_zero,zero_mul,sub_zero,zero_add]
    have h1 : 0 ≤ n-x := by linarith
    have hn : 0 ≤ n := by linarith
    positivity

end Erdos176.Quartic
