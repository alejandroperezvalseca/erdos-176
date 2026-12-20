import Erdos176.Boost.Budget
import Erdos176.Boost.Cover
import Erdos176.Boost.Triangles

/-! Inject the inner moment into the budget at a fixed d. -/
namespace Erdos176.Boost
open Finset

lemma interior (n q d x r i : ℕ) (hi : inside n q d x r i) :
    Many.weights n q i (i+r) (x-i*d,d) = coef q r i := by
  obtain ⟨h0,h1,h2⟩ := hi
  have he : x-i*d+q*d=x+(q-i)*d := by
    have := Nat.mul_le_mul_right d (show i ≤ q by omega)
    rw [Nat.sub_mul]
    omega
  have ha : 2*q ≤ x-i*d := by omega
  have hb : x-i*d+q*d+2*q ≤ n := by omega
  simp only [Many.weights,wt,extWt,coef,Nat.mul_one,Nat.mul_two]
  rw [Nat.cast_sub (show x-i*d+q*d ≤ n by omega),
      Nat.cast_sub (show i ≤ x-i*d by omega),
      Nat.cast_sub (show x-i*d+q*d+(q-i) ≤ n by omega),
      Nat.cast_sub (show i+r ≤ x-i*d by omega),
      Nat.cast_sub (show x-i*d+q*d+(q-(i+r)) ≤ n by omega),
      Nat.cast_sub (show i+(i+r) ≤ x-i*d by omega),
      Nat.cast_sub (show x-i*d+q*d+(q+q-(i+(i+r))) ≤ n by omega)]
  simp only [Nat.cast_add,Nat.cast_sub (show i ≤ q by omega),Nat.cast_sub h0,
    Nat.cast_sub (show i+(i+r) ≤ q+q by omega)]
  ring

abbrev Triple := (ℕ × ℕ) × ℕ

def imageAt (A d : ℕ) (z : Triple) : Triple :=
  ((z.2,z.2+z.1.2), A+z.1.1-z.2*d)

def summand (n q d A : ℕ) (f : ℕ → ℤ) (z : Triple) : ℤ :=
  if z.1.2=0 then 0 else piece n q d (A+z.1.1) z.1.2 z.2 *
    ap (d+1) (fun u => f (A+u)) z.1.1 z.1.2 ^ 2

lemma keep (n q d A u r i : ℕ) (f : ℕ → ℤ)
    (h : summand n q d A f ((u,r),i) ≠ 0) : 0 < r ∧ inside n q d (A+u) r i := by
  by_cases hr : r=0
  · simp [summand,hr] at h
  by_cases hi : inside n q d (A+u) r i
  · exact ⟨by omega,hi⟩
  simp [summand,piece,hi] at h

lemma inject_terms (n q d A B : ℕ) (hq : 1 ≤ q) (f : ℕ → ℤ) :
    ∑ z ∈ box B ×ˢ range (q+1), summand n q d A f z ≤ sectionMass n q f d := by
  let S := (box B ×ˢ range (q+1)).filter (fun z => summand n q d A f z ≠ 0)
  have he : ∑ z ∈ box B ×ˢ range (q+1), summand n q d A f z =
      ∑ z ∈ S, summand n q d A f z := by
    simp [S,sum_filter]
    apply sum_congr rfl
    intro x _
    split <;> simp_all
  have him : S.image (imageAt A d) ⊆ box (q+1) ×ˢ range n := by
    intro w hw
    obtain ⟨⟨⟨u,r⟩,i⟩,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨_,h0,h1,h2⟩ := keep n q d A u r i f (mem_filter.mp hz).2
    simp only [imageAt,box,mem_product,mem_range]
    omega
  have hinj : Set.InjOn (imageAt A d) ↑S := by
    rintro ⟨⟨u,r⟩,i⟩ hz ⟨⟨v,s⟩,j⟩ hw heq
    obtain ⟨_,_,h1,_⟩ := keep n q d A u r i f (mem_filter.mp hz).2
    obtain ⟨_,_,h2,_⟩ := keep n q d A v s j f (mem_filter.mp hw).2
    simp only [imageAt,Prod.mk.injEq] at heq ⊢
    obtain ⟨⟨rfl,heq⟩,h3⟩ := heq
    omega
  rw [he]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg him
    (fun p hp _ => term_nonneg n q f d p hp))
  rw [sum_image hinj]
  apply sum_le_sum
  rintro ⟨⟨u,r⟩,i⟩ hz
  obtain ⟨hr,hi⟩ := keep n q d A u r i f (mem_filter.mp hz).2
  have hx : i*d ≤ A+u := by have := hi.2.1; omega
  simp only [summand,imageAt,term,if_neg hr.ne',if_pos (show i < i+r by omega),
    piece,if_pos hi,interior n q d (A+u) r i hi,square,path,ap,Nat.sub_add_cancel hx,
    Nat.add_sub_cancel_left,Nat.add_assoc]
  exact le_rfl

lemma transfer (n q d A B : ℕ) (hd : 1 ≤ d) (hdq : d ≤ q)
    (ha : 30*q+3*d^2 ≤ 10*A) (hb : 0 < B) (hn : B+2*A=n)
    (ht : 5*q^2 ≤ 3*B) (hk : 5*q*d ≤ 2*B) (f : ℕ → ℤ) :
    4*(q:ℤ)^2 * short B d q (fun u => f (A+u)) ≤
      3*(B:ℤ)^2 * sectionMass n q f d := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (inject_terms n q d A B (by omega) f) (by positivity))
  rw [short,sum_product (s:=box B) (t:=range (q+1)),mul_sum,mul_sum]
  apply sum_le_sum
  rintro ⟨u,r⟩ _
  by_cases hr : r=0
  · simp [active,summand,hr]
  simp only [active,summand,if_neg hr,← sum_mul]
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hn0 : 0 ≤ cover n q d (A+u) r :=
    sum_nonneg fun i _ => piece_nonneg n q d (A+u) r i
  by_cases hw : tw B d q (u,r) = 0
  · rw [hw,mul_zero]
    exact mul_nonneg (by positivity) hn0
  have h1 := wt_support (left_ne_zero_of_mul hw)
  have h2 := right_ne_zero_of_mul hw
  simp only [tri,Nat.add_zero, Nat.cast_ne_zero] at h2
  simp only at h1
  let v := B-(u+d*r)
  have he := covered n q d A B u v r hd hdq (by omega) (by omega) ha hb h1.1
    (by unfold v;omega) (by unfold v;omega) hn ht hk
  unfold cover at he
  simp only [tw,wt,tri,Nat.add_zero,Nat.cast_sub (show r ≤ q by omega)]
  unfold v at he
  linarith only [he]

end Erdos176.Boost
