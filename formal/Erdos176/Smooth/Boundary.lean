import Erdos176.Smooth.Turn
import Erdos176.Smooth.Error

/-! Encode the exposed windows by pairs of residues. Move the single overlap at each step to position zero. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {P Q : ℤ × ℤ}

def target (k : ℕ) (P : ℤ × ℤ) := P.1+(k:ℤ)*P.2
def label (k : ℕ) (d : ℤ) := if 0 < d then d else d+(k:ℤ)+1
def key (k : ℕ) (P : ℤ × ℤ) :=
  if 0 < P.2 then nextSite k P-edge k else
    if target k P=0 then (0:ℤ) else nextSite k P+k+1
def encode (k : ℕ) (P : ℤ × ℤ) : Circle k × Circle k :=
  ((key k P:Circle k), (label k P.2:Circle k))

lemma location (hk : 1 ≤ k) (hP : P ∈ exposed k) :
    0 < label k P.2 ∧ label k P.2 ≤ k ∧ 0 ≤ key k P ∧ key k P ≤ k ∧
    ((0<P.2 ∧ 0 < key k P ∧ key k P ≤ label k P.2) ∨
      (P.2<0 ∧ ((key k P=0 ∧ target k P=0) ∨
        (label k P.2<key k P ∧ target k P ≠ 0)))) := by
  obtain ⟨hh,h⟩ := mem_filter.mp hP
  obtain ⟨hx,hd⟩ := (mem_field hk).mp hh
  obtain ⟨hne,hy⟩ := (mem_used hk).mp hd
  have ht := extent hk hx hy
  have he : nextSite k P = target k P+P.2 := by unfold nextSite target;ring
  change inside k (target k P) at hy
  change ¬inside k (nextSite k P) at h
  unfold inside at hy h
  unfold key label edge
  split_ifs <;> omega

lemma zcast_inj (ha : 0 ≤ x) (hb : x ≤ k) (hc : 0 ≤ y) (hd : y ≤ k)
    (he : (x:Circle k)=(y:Circle k)) : x=y := by
  have h (z : ℤ) (hz : 0≤z) (hu : z≤k) : (z:Circle k).val=z.toNat := by
    have hh : ((z.toNat:ℕ):Circle k)=(z:Circle k) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hz]
    rw [← hh,ZMod.val_natCast_of_lt (by omega)]
  have he' := congrArg ZMod.val he
  rw [h x ha hb,h y hc hd] at he'
  omega

lemma encode_inj (hk : 1 ≤ k) : Set.InjOn (encode k) ↑(exposed k) := by
  intro P hP Q hQ he
  obtain ⟨hp,hp',ha,hb,h⟩ := location hk hP
  obtain ⟨hq,hq',hc,hd,h'⟩ := location hk hQ
  have hx := zcast_inj ha hb hc hd (congrArg Prod.fst he)
  have hy := zcast_inj hp.le hp' hq.le hq' (congrArg Prod.snd he)
  have hs : P.2=Q.2 := by
    have := show (0<P.2 ∧ 0<Q.2) ∨ (P.2<0 ∧ Q.2<0) by omega
    unfold label at hy
    split_ifs at hy <;> omega
  apply Prod.ext _ hs
  have hm : Q.2<0 → (target k P=0 ↔ target k Q=0) := by omega
  unfold key at hx
  simp only [nextSite,target,hs] at hx hm
  split_ifs at hx <;> omega

lemma encode_eq (hk : 1 ≤ k) (hP : P ∈ exposed k) :
    encode k P = (if target k P=0 then (0:Circle k) else P.1, (P.2:Circle k)) := by
  have he : (edge k:Circle k) = 0 := by
    rw [edge,show (k:ℤ)^2-1=((k:ℤ)-1)*(k+1) by ring,Int.cast_mul,Int.cast_add,Int.cast_one,
      Int.cast_natCast,← Nat.cast_add_one,ZMod.natCast_self,mul_zero]
  have addP (a : ℤ) : ((a+k+1:ℤ):Circle k) = (a:Circle k) := by
    rw [add_assoc,Int.cast_add,Int.cast_add,Int.cast_natCast,Int.cast_one,
      ← Nat.cast_add_one,ZMod.natCast_self,add_zero]
  apply Prod.ext
  · have hh := location hk hP
    have hx : 0<P.2 → target k P ≠ 0 := by
      have hy : 0 ≤ P.1 := ((mem_field hk).mp (mem_filter.mp hP).1).1.1
      intro hd
      unfold target
      exact ne_of_gt (add_pos_of_nonneg_of_pos hy (by positivity))
    change (key k P:Circle k) = _
    by_cases hp : 0<P.2
    · simp only [key,if_pos hp,Int.cast_sub,next_cast,he,sub_zero,if_neg (hx hp)]
    by_cases hz : target k P=0
    · simp only [key,if_neg hp,if_pos hz,Int.cast_zero]
    · simp only [key,if_neg hp,if_neg hz,addP,next_cast]
  · change (label k P.2:Circle k) = (P.2:Circle k)
    unfold label
    split_ifs
    · rfl
    · exact addP _

lemma edge_size (hk : 1 ≤ k) : (exposed k).card ≤ (k+1)*k := by
  let E := (univ : Finset (Circle k)) ×ˢ ((univ : Finset (Circle k)).erase 0)
  have h : Set.MapsTo (encode k) ↑(exposed k) ↑E := by
    intro P hP
    obtain ⟨hp,hp',_⟩ := location hk hP
    refine mem_product.mpr ⟨mem_univ _,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
    intro he
    have ht := zcast_inj hp.le hp' le_rfl (show (0:ℤ)≤k by omega) (by rw [Int.cast_zero];exact he)
    omega
  have hb := card_le_card_of_injOn _ h (encode_inj hk)
  simpa only [E,card_product,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
    Nat.add_sub_cancel] using hb

end Erdos176.Smooth
