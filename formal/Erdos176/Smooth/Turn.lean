import Erdos176.Smooth.Mass
import Erdos176.Mirror.Omissions

/-! Reverse the progression one position beyond its end. The middle k terms cancel exactly. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {P : ℤ × ℤ} {G : Circle k → Circle k → ℤ}

def nextSite (k : ℕ) (P : ℤ × ℤ) := P.1+((k:ℤ)+1)*P.2
def turn (k : ℕ) (P : ℤ × ℤ) := (nextSite k P,-P.2)
def inner (k : ℕ) (P : ℤ × ℤ) := inside k (nextSite k P)

instance (k : ℕ) (P : ℤ × ℤ) : Decidable (inner k P) := by
  unfold inner inside
  infer_instance

def exposed (k : ℕ) := (field k).filter (fun P => ¬inner k P)
def mid (k : ℕ) (f : ℕ → ℤ) (P : ℤ × ℤ) := zsum k f P-atIdx f P.1

lemma next_turn (k : ℕ) (P : ℤ × ℤ) : nextSite k (turn k P) = P.1 := by
  simp [nextSite,turn]

lemma turn_turn (k : ℕ) (P : ℤ × ℤ) : turn k (turn k P) = P := by
  change (nextSite k (turn k P),-(turn k P).2) = P
  rw [next_turn]
  simp [turn]

lemma first_step (hk : 1 ≤ k) (hP : P ∈ field k) : inside k (P.1+P.2) := by
  obtain ⟨hx,hd⟩ := (mem_field hk).mp hP
  simpa only [one_mul] using between hx ((mem_used hk).mp hd).2 (s:=1) (by omega) (by omega)

lemma turn_inner (hk : 1 ≤ k) (hP : P ∈ (field k).filter (inner k)) :
    turn k P ∈ (field k).filter (inner k) := by
  obtain ⟨hh,h⟩ := mem_filter.mp hP
  obtain ⟨hx,hd⟩ := (mem_field hk).mp hh
  refine mem_filter.mpr ⟨(mem_field hk).mpr ⟨h,(mem_used hk).mpr
    ⟨neg_ne_zero.mpr ((mem_used hk).mp hd).1,?_⟩⟩,?_⟩
  · rw [show (turn k P).1+k*(turn k P).2=P.1+P.2 by unfold turn nextSite;dsimp;ring]
    exact first_step hk hh
  · rw [inner,next_turn]
    exact hx

lemma mid_turn (k : ℕ) (f : ℕ → ℤ) (P : ℤ × ℤ) :
    mid k f (turn k P)=mid k f P := by
  simp only [mid,zsum,turn]
  have hw := window_move k f P.1 P.2
  have he : window k f (nextSite k P) (-P.2)=window k f (P.1+P.2) P.2 := by
    rw [show nextSite k P=P.1+P.2+k*P.2 by unfold nextSite;ring,reverse_window]
  rw [he,nextSite]
  linarith only [hw]

lemma mid_small (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hP : P ∈ field k) :
    |mid k f P| ≤ 1 := by
  obtain ⟨hd,hx⟩ := (mem_used hk).mp ((mem_field hk).mp hP).2
  have hu := first_step hk hP
  have hb : P.1+P.2+((k-1:ℕ):ℤ)*P.2=P.1+k*P.2 := by
    rw [Nat.cast_sub hk,Nat.cast_one]
    ring
  have hh := signed_small safe _ _ hd hu.1 hu.2 (by rw [hb];exact hx.1) (by rw [hb];exact hx.2)
  have he (r : ℕ) : P.1+↑(r+1:ℕ)*P.2=P.1+P.2+r*P.2 := by push_cast;ring
  rw [mid,zsum,window,sum_range_succ']
  simp only [he,Nat.cast_zero,zero_mul,add_zero,add_sub_cancel_right]
  exact hh

lemma next_cast (k : ℕ) (P : ℤ × ℤ) : (nextSite k P:Circle k) = (P.1:Circle k) := by
  unfold nextSite
  push_cast
  rw [← Nat.cast_add_one,ZMod.natCast_self,zero_mul,add_zero]

lemma flip_cast (k : ℕ) (P : ℤ × ℤ) :
    ((flipped k P).1:Circle k) = (P.1:Circle k)-P.2 := by
  have he : (flipped k P).1=nextSite k P-P.2 := by unfold nextSite flipped;dsimp;ring
  rw [he,Int.cast_sub,next_cast]

lemma interior_cancel (hk : 1 ≤ k) (f : ℕ → ℤ) (hg : ∀ b d, G b (-d) = -G b d) :
    (∑ P ∈ field k, mid k f P*lift G P) =
    ∑ P ∈ exposed k, mid k f P*lift G P := by
  let T (P : ℤ × ℤ) := mid k f P*lift G P
  have he : (∑ P ∈ (field k).filter (inner k), T P) =
      ∑ P ∈ (field k).filter (inner k), -T P := by
    refine sum_bij' (fun P _ => turn k P) (fun P _ => turn k P) ?_ ?_ ?_ ?_ ?_
    · exact fun _ h => turn_inner hk h
    · exact fun _ h => turn_inner hk h
    · exact fun P _ => turn_turn k P
    · exact fun P _ => turn_turn k P
    · intro P _
      have h : lift G (turn k P)= -lift G P := by
        change G (nextSite k P) ((-P.2:ℤ):Circle k) = -G P.1 P.2
        rw [Int.cast_neg,hg,next_cast]
      simp only [T,h,mid_turn,mul_neg,neg_neg]
  rw [sum_neg_distrib] at he
  have hz : (∑ P ∈ (field k).filter (inner k), T P)=0 := by omega
  change (∑ P ∈ field k, T P)= ∑ P ∈ exposed k, T P
  rw [← sum_filter_add_sum_filter_not (field k) (inner k) T,hz,zero_add]
  rfl

lemma twice_sum (hk : 1 ≤ k) (f : ℕ → ℤ) (hg : ∀ b d, G b (-d) = -G b d) :
    (∑ P ∈ field k, zsum k f P*(lift G P-G ((P.1:Circle k)-P.2) P.2)) =
      2*(∑ P ∈ field k, atIdx f P.1*lift G P)+2*(∑ P ∈ exposed k, mid k f P*lift G P) := by
  have he := Mirror.flip_sum hk (fun P => zsum k f P*lift G P)
  have hz (P : ℤ × ℤ) : zsum k f (flipped k P)=zsum k f P := reverse_window k f P.1 P.2
  have hl (P : ℤ × ℤ) : lift G (flipped k P)= -G ((P.1:Circle k)-P.2) P.2 := by
    rw [lift,flip_cast]
    change G _ ((-P.2:ℤ):Circle k) = _
    rw [Int.cast_neg,hg]
  simp only [hz,hl,mul_neg,sum_neg_distrib] at he
  rw [← interior_cancel hk f hg]
  simp only [mid,mul_sub,sub_mul,sum_sub_distrib]
  linarith only [he]

end Erdos176.Smooth
