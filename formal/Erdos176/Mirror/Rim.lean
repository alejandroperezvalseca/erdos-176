import Erdos176.Mirror.Gaps

/-! Count the steps from a given site for which the opposite site leaves its strip. -/
namespace Erdos176.Mirror
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 850000

def gap (k i j : ℕ) : ℤ := (k:ℤ)-i-j
def rim (i : ℕ) := max 1 i

lemma low (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1)
    (hx : (j:ℤ)*(k+1) ≤ x) (hd : 0 ≤ x+k*d) :
    (i:ℤ)*(k+1) ≤ x+gap k i j*d+gap k i j*rim i := by
  have he : (0:ℤ) < gap k i j := by unfold gap;omega
  have h0 := mul_le_mul_of_nonneg_left (show (i:ℤ) ≤ j by omega)
    (show (0:ℤ) ≤ i+(j:ℤ) by omega)
  have hl : (i:ℤ)*((i:ℤ)+j)+(j:ℤ) ≤ x+gap k i j*d := by
    rcases le_or_gt (-(j:ℤ)) d with h|h
    · have hh := mul_le_mul_of_nonneg_left h he.le
      unfold gap at *
      linarith only [hx,h0,hh]
    · have h' : (j:ℤ)+1 ≤ -d := by omega
      have hh := mul_le_mul_of_nonneg_left h' (show (0:ℤ) ≤ i+(j:ℤ) by omega)
      unfold gap
      linarith only [hd,h0,hh,Nat.cast_nonneg (α:=ℤ) i]
  have hr := mul_le_mul_of_nonneg_left (show (i:ℤ) ≤ rim i by unfold rim;omega) he.le
  unfold gap at *
  linarith only [hl,hr,show (i:ℤ) ≤ j by omega]

lemma high (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1)
    (hx : (j:ℤ)*(k+1)+1 ≤ x) (hd : 0 ≤ x+k*d) :
    (i:ℤ)*(k+1)+1 ≤ x+gap k i j*d+gap k i j*rim i := by
  by_cases hz : i = 0
  · subst i
    have hn : 0 ≤ x+gap k 0 j*d := by
      rcases le_total d 0 with h|h
      · have htt := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℤ) j) h
        unfold gap
        rw [Nat.cast_zero]
        linarith only [hd,htt]
      · exact add_nonneg (by linarith only [hx,show (0:ℤ) ≤ j*((k:ℤ)+1) by positivity])
          (mul_nonneg (by unfold gap;omega) h)
    simp only [show rim 0 = 1 by decide,Nat.cast_one,mul_one,Nat.cast_zero,zero_mul,zero_add]
    unfold gap at *
    omega
  have he : (0:ℤ) < gap k i j := by unfold gap;omega
  have h0 := mul_le_mul_of_nonneg_left (show (i:ℤ) ≤ j by omega)
    (show (0:ℤ) ≤ i+(j:ℤ) by omega)
  have hr := mul_le_mul_of_nonneg_left (show (i:ℤ) ≤ rim i by unfold rim;omega) he.le
  rcases le_or_gt (-(j:ℤ)) d with h|h
  · have hh := mul_le_mul_of_nonneg_left h he.le
    unfold gap at *
    linarith only [hx,h0,hh,hr,show (i:ℤ) ≤ j by omega]
  · have h' : (j:ℤ)+1 ≤ -d := by omega
    have hh := mul_le_mul_of_nonneg_left h' (show (0:ℤ) ≤ i+(j:ℤ) by omega)
    unfold gap at *
    linarith only [hd,h0,hh,hr,show (1:ℤ) ≤ j by omega]

instance (k i : ℕ) (x : ℤ) : Decidable (core k i x) := by
  unfold core
  infer_instance

def leaves (k i j : ℕ) (x : ℤ) := (used k x).filter
    (fun d => ¬core k i (x+gap k i j*d))

lemma card_leaves (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1)
    (hx : core k j x) : (leaves k i j x).card ≤ rim i := by
  apply span_bound
  intro a ha b hb
  obtain ⟨ha',ha''⟩ := mem_filter.mp ha
  obtain ⟨hb',hb''⟩ := mem_filter.mp hb
  have hk : 1 ≤ k := by omega
  have ha0 := ((mem_used hk).mp ha').2
  have hb0 := ((mem_used hk).mp hb').2
  have hp : (0:ℤ) < gap k i j := by unfold gap;omega
  by_contra! h
  have hh := mul_le_mul_of_nonneg_left h hp.le
  have hl := low hi hj hx.1 ha0.1
  have hu := high hi hj (x:=(k:ℤ)^2-1-x) (d:= -b)
    (by linarith only [hx.2]) (by linarith only [hb0.2])
  have ha1 : x+gap k i j*a < (i:ℤ)*(k+1) := by
    by_contra! he
    exact ha'' ⟨he,by linarith only [hh,hu]⟩
  have hb1 : ((k:ℤ)-1-i)*(k+1) ≤ x+gap k i j*b := by
    by_contra! he
    exact hb'' ⟨by linarith only [hh,hl],he⟩
  obtain ⟨c,hc,he⟩ := mem_image.mp (mem_erase.mp ha').2
  obtain ⟨v,hv,he'⟩ := mem_image.mp (mem_erase.mp hb').2
  have hd : b-a ≤ (k:ℤ)-1 := by
    have := mem_range.mp hv
    omega
  have h1 := mul_le_mul_of_nonneg_left hd hp.le
  have h2 := mul_le_mul_of_nonneg_left (show (i:ℤ) ≤ j by omega)
    (show (0:ℤ) ≤ (k:ℤ)-1 by omega)
  unfold gap at *
  linarith only [h1,h2,ha1,hb1,show 4*(i:ℤ)+3 ≤ k by omega]

end Erdos176.Mirror
