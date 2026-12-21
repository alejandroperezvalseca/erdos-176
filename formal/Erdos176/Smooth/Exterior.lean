import Erdos176.Smooth.Pairing

/-! For the outer test use only pairs of positions in the complete columns. Exactly one available step is discarded. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def narrowed (k : ℕ) (x : ℤ) := (used k x).filter (fun d => core k 0 (x+((k:ℤ)+1)*d))

def selectOuter (k : ℕ) (P : ℤ × ℤ) :=
  core k 0 (P.1-P.2) ∧ core k 0 (target k P)

instance (k : ℕ) (P : ℤ × ℤ) : Decidable (selectOuter k P) := by
  unfold selectOuter
  infer_instance

def outer (k : ℕ) (f : ℕ → ℤ) (P : ℤ × ℤ) :=
  if selectOuter k P then contrast k 0 f (P.1-P.2) else 0
def beyond (k : ℕ) (f : ℕ → ℤ) := both k (outer k f)

lemma core_between (hx : core k 0 x) (hy : core k 0 (x+((k:ℤ)+1)*d))
    {s : ℤ} (hs : 0 ≤ s) (ht : s ≤ (k:ℤ)+1) : core k 0 (x+s*d) := by
  unfold core at *
  rcases le_total d 0 with h|h
  · have := mul_nonpos_of_nonneg_of_nonpos hs h
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) h
    constructor <;> linarith
  · have := mul_nonneg hs h
    have := mul_nonneg (sub_nonneg.mpr ht) h
    constructor <;> linarith

lemma narrowed_mem (hk : 1 ≤ k) (hx : core k 0 x) :
    d ∈ narrowed k x ↔ d ≠ 0 ∧ core k 0 (x+((k:ℤ)+1)*d) := by
  rw [narrowed,mem_filter,mem_used hk]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  exact fun h => ⟨⟨h.1,core_in (core_between hx h.2 (by omega) (by omega))⟩,h.2⟩

lemma narrowed_cell (hk : 1 ≤ k) {b : ℕ} (hb : b<k+1) (hr : r<height k 0) :
    narrowed k (Center.cell k 0 b r) =
    ((range (height k 0)).image (fun t : ℕ => (t:ℤ)-r)).erase 0 := by
  let z := Center.cell k 0 b r
  ext d
  rw [narrowed_mem hk (cell_core hb hr),mem_erase,mem_image]
  apply and_congr_right
  intro _
  constructor
  · intro hx
    obtain ⟨c,hc,t,ht,he⟩ := core_cell hx
    have hy := congrArg (index k) he
    have hx' : index k (z+((k:ℤ)+1)*d)=b := by
      rw [index,Int.cast_add,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_one,
        ← Nat.cast_add_one,ZMod.natCast_self,zero_mul,add_zero]
      exact cell_index hb _ _
    rw [hx',cell_index (mem_range.mp hc)] at hy
    subst c
    rw [cells_step 0 b r t k] at he
    exact ⟨t,ht,mul_left_cancel₀ (show (k:ℤ)+1 ≠ 0 by omega) (add_left_cancel he.symm)⟩
  rintro ⟨t,ht,rfl⟩
  rw [← cells_step]
  exact cell_core hb (mem_range.mp ht)

lemma narrow_sum (hk : 1 ≤ k) {b : ℕ} (hb : b<k+1) (hr : r<height k 0) (F : ℤ → ℤ) :
    (∑ d ∈ narrowed k (Center.cell k 0 b r), F d) =
      (∑ t ∈ range (height k 0), F ((t:ℤ)-r))-F 0 := by
  have hh : Set.InjOn (fun t : ℕ => (t:ℤ)-r) ↑(range (height k 0)) := by
    intro a _ b _ he
    dsimp only at he
    omega
  have hz : (0:ℤ) ∈ (range (height k 0)).image (fun t : ℕ => (t:ℤ)-r) :=
    mem_image.mpr ⟨r,mem_range.mpr hr,sub_self _⟩
  rw [narrowed_cell hk hb hr,← sum_image hh]
  exact eq_sub_of_add_eq (sum_erase_add _ _ hz)

lemma narrowed_size (hk : 1 ≤ k) (hx : core k 0 x) : ((narrowed k x).card:ℤ)=(k:ℤ)-2 := by
  obtain ⟨b,hb,t,ht,rfl⟩ := core_cell hx
  have he := narrow_sum hk (mem_range.mp hb) (mem_range.mp ht) (fun _ => (1:ℤ))
  simpa only [sum_const,nsmul_eq_mul,card_range,mul_one,height_int (by omega : 2*0<k),
    Nat.cast_zero,mul_zero,sub_zero,show (k:ℤ)-1-1=(k:ℤ)-2 by omega] using he

lemma narrow_omit (hk : 1 ≤ k) (hx : core k 0 x) (F : ℤ → ℤ) :
    ∃ d ∈ used k x, (∑ e ∈ narrowed k x, F e) = (∑ e ∈ used k x, F e)-F d := by
  have hs : narrowed k x ⊆ used k x := filter_subset _ _
  have hn := narrowed_size hk hx
  have hu := card_used hk (core_in hx)
  have he : (used k x \ narrowed k x).card=1 := by rw [card_sdiff_of_subset hs];omega
  obtain ⟨d,hd⟩ := card_eq_one.mp he
  have hm := sum_sdiff hs (f:=F)
  rw [hd,sum_singleton] at hm
  exact ⟨d,(mem_sdiff.mp (show d ∈ used k x \ narrowed k x by rw [hd];simp)).1,by omega⟩

lemma narrow_field (hk : 1 ≤ k) (hx : core k 0 x) (hd : d ∈ narrowed k x) :
    (x+d,d) ∈ field k ∧ selectOuter k (x+d,d) := by
  obtain ⟨hn,hb⟩ := (narrowed_mem hk hx).mp hd
  have hu : core k 0 (x+d) := by simpa using core_between hx hb (s:=1) (by omega) (by omega)
  have he : (x+d)+(k:ℤ)*d=x+((k:ℤ)+1)*d := by ring
  simp only [mem_field hk,mem_used hk,selectOuter,target,add_sub_cancel_right,he]
  exact ⟨⟨core_in hu,hn,core_in hb⟩,hx,hb⟩

lemma outer_lift (hk : 1 ≤ k) (f : ℕ → ℤ) (H : Vector) :
    bracket k (outer k f) H =
      ∑ x ∈ (square k).filter (fun x => core k 0 x),
        ∑ d ∈ narrowed k x, contrast k 0 f x*H (x+d,d) := by
  simp only [bracket,outer,ite_mul,zero_mul,← sum_filter]
  symm
  rw [sum_sigma' (σ:=fun _ : ℤ => ℤ)]
  refine sum_bij (fun u _ => (u.1+u.2,u.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x,d⟩ h
    obtain ⟨hx,hd⟩ := mem_sigma.mp h
    exact mem_filter.mpr (narrow_field hk (mem_filter.mp hx).2 hd)
  · rintro ⟨x,d⟩ _ ⟨y,e⟩ _ he
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨hx,rfl⟩
    rw [add_right_cancel hx]
  · rintro ⟨a,d⟩ h
    obtain ⟨hf,hx,hy⟩ := mem_filter.mp h
    have hn := ((mem_used hk).mp ((mem_field hk).mp hf).2).1
    refine ⟨⟨a-d,d⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (core_in hx),hx⟩,
      (narrowed_mem hk hx).mpr ⟨hn,?_⟩⟩,?_⟩
    · change core k 0 (a+(k:ℤ)*d) at hy
      rw [show (a-d)+((k:ℤ)+1)*d=a+k*d by ring]
      exact hy
    · simp
  · rintro ⟨x,d⟩ _
    simp

end Erdos176.Smooth
