import Erdos176.Quartic.Rates

/-! Supermodularity after grouping by slot separation. All cuts and quadrature nodes
are rational. This avoids any regularity assumptions at the ends of the interval. -/
namespace Erdos176.Quartic
open Finset
set_option maxHeartbeats 1000000

def kernel (h : ℕ) (n x y d : ℚ) := group h (fun _ => raw n) x y d
def loss (h : ℕ) (n r x y d : ℚ) := group h (rate n h r) x y d

def leftCuts (h : ℕ) (r x y d : ℚ) :=
  ((range (h+1)).image (fun i : ℕ => (x-i*d)/(i+r))) ∪
  ((range (h+1)).image (fun i : ℕ => (y-((h:ℚ)-i)*d)/((h:ℚ)-i)))
def rightCuts (h : ℕ) (r x y d : ℚ) :=
  ((range (h+1)).image (fun i : ℕ => (x-i*d)/(i:ℚ))) ∪
  ((range (h+1)).image (fun i : ℕ => (y-((h:ℚ)-i)*d)/((h:ℚ)-i+r)))

lemma kernel_drop (h : ℕ) (n r x y d u v : ℚ) (hr : 0 ≤ r) (huv : u < v)
    (hc : clear (leftCuts h r x y d) u v) :
    kernel h n (x-r*u) y (d+u) - kernel h n (x-r*v) y (d+v) =
      quad u v (fun t => loss h n r (x-r*t) y (d+t)) := by
  unfold kernel loss group
  rw [← sum_sub_distrib, ← quad_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : (i:ℚ) ≤ h := by exact_mod_cast mem_range_succ_iff.mp hi
  have e (t : ℚ) : x-r*t-i*(d+t) = x-i*d-((i:ℚ)+r)*t := by ring
  have e' (t : ℚ) : y-((h:ℚ)-i)*(d+t) = y-((h:ℚ)-i)*d-((h:ℚ)-i)*t := by ring
  simp only [e,e']
  apply raw_change n h r i _ _ u v (Nat.cast_nonneg _) hi' hr huv
  · exact hc _ (mem_union_left _ (mem_image_of_mem _ hi))
  · exact hc _ (mem_union_right _ (mem_image_of_mem _ hi))

lemma loss_drop (h : ℕ) (n r x y d u v : ℚ) (hr : 1 ≤ r)
    (hd : 0 ≤ d) (hn : n = x+y+r*d) (hu : 0 ≤ u) (huv : u < v)
    (hc : clear (rightCuts h r x y d) u v) :
    quad u v (fun t => group h (mixed n (h+r) r) x (y-r*t) (d+t)) ≤
      loss h n r x (y-r*u) (d+u) - loss h n r x (y-r*v) (d+v) := by
  unfold loss group
  rw [← sum_sub_distrib, ← quad_sum]
  apply sum_le_sum
  intro i hi
  have hi' : (i:ℚ) ≤ h := by exact_mod_cast mem_range_succ_iff.mp hi
  have e (t : ℚ) : x-i*(d+t) = x-i*d-(i:ℚ)*t := by ring
  have e' (t : ℚ) : y-r*t-((h:ℚ)-i)*(d+t) = y-((h:ℚ)-i)*d-((h:ℚ)-i+r)*t := by ring
  simp only [e,e']
  have hr' : 0 ≤ r := by linarith
  apply rate_change n h r i _ _ u v (Nat.cast_nonneg _) hi' hr' huv (by linarith)
  · linarith only [hn,mul_nonneg (Nat.cast_nonneg (α:=ℚ) h) hd,mul_nonneg hr' hd]
  · exact hc _ (mem_union_left _ (mem_image_of_mem _ hi))
  · exact hc _ (mem_union_right _ (mem_image_of_mem _ hi))

lemma loss_decreases (h : ℕ) (n r x y d : ℚ) (hr : 1 ≤ r)
    (hd : 0 ≤ d) (hn : n = x+y+r*d) :
    loss h n r x (y-r) (d+1) ≤ loss h n r x y d := by
  suffices hh : (fun t => loss h n r x (y-r*t) (d+t)) 1 ≤
      (fun t => loss h n r x (y-r*t) (d+t)) 0 by simpa using hh
  refine pieces (fun t => loss h n r x (y-r*t) (d+t)) (rightCuts h r x y d) 0 1 (by norm_num) ?_
  intro u v hu huv _ hc
  apply sub_nonneg.mp
  apply le_trans _ (loss_drop h n r x y d u v hr hd hn hu huv hc)
  have he : quad u v (fun _ => 0) = 0 := by simp [quad]
  rw [← he]
  apply quad_mono huv
  intro t ht _
  apply group_mixed h n r x (y-r*t) (d+t) hr (by linarith)
  linarith

theorem kernel_nonneg (h : ℕ) (n r x y d : ℚ) (hr : 1 ≤ r)
    (hd : 0 ≤ d) (hn : n = x+y+r*d) :
    0 ≤ kernel h n x y d - kernel h n (x-r) y (d+1) -
      kernel h n x (y-r) (d+1) + kernel h n (x-r) (y-r) (d+2) := by
  let F (t : ℚ) := kernel h n (x-r*t) y (d+t) - kernel h n (x-r*t) (y-r) (d+1+t)
  suffices hh : F 1 ≤ F 0 by
    simp only [F,mul_one,mul_zero,sub_zero,add_zero,show d+1+1=d+2 by ring] at hh
    linarith
  apply pieces F (leftCuts h r x y d ∪ leftCuts h r x (y-r) (d+1)) 0 1 (by norm_num)
  intro u v hu huv _ hc
  have hr' : 0 ≤ r := by linarith
  have h1 := kernel_drop h n r x y d u v hr' huv
    (fun t ht => hc t (mem_union_left _ ht))
  have h2 := kernel_drop h n r x (y-r) (d+1) u v hr' huv
    (fun t ht => hc t (mem_union_right _ ht))
  have h3 : quad u v (fun t => loss h n r (x-r*t) (y-r) (d+1+t)) ≤
      quad u v (fun t => loss h n r (x-r*t) y (d+t)) := by
    apply quad_mono huv
    intro t ht _
    rw [show d+1+t=d+t+1 by ring]
    apply loss_decreases h n r (x-r*t) y (d+t) hr (by linarith)
    linarith
  unfold F
  linarith only [h1,h2,h3]

end Erdos176.Quartic
#print axioms Erdos176.Quartic.kernel_nonneg
