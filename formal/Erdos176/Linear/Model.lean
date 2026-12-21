import Erdos176.Linear.Correlation

/-! All estimates needed for the transition and second moment arguments. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

structure Model (k m H h : ℕ) [NeZero k] (f : ℕ → ℤ) where
  R : Finset (ZMod k)
  σ : ZMod k → ℤ
  w : ZMod (k+1) → ℤ
  hf : Period.Signs f
  hs : binary σ
  hw : binary w
  scale : Scale k H
  even : 2*h=k+1
  span : k≤m*H
  length : m≤k
  starts : ∀ t : ℕ, t<m → (t:ZMod k) ∈ R
  pure : (k:ℤ) ≤ 4*H*(Rᶜ.card:ℤ)
  mixed : (k:ℤ) ≤ (R.card:ℤ)*H
  sums : (H:ℤ)^13 * mass R f ≤ 50*(k:ℤ)^3
  sites : (H:ℤ)^12 * errors k f (predict R σ w) ≤ 500*(k:ℤ)^2
  halves : (H:ℤ)^11 * badHalf w h ≤ 10000*(k:ℤ)
  average : ∀ s : ZMod (k+1), s≠0 → (H:ℤ)^11*correlate w s ≤ 10000*(k:ℤ)^2

variable [NeZero k] {h : ℕ}

theorem obtain_model (safe : Safe (size k+m) k f) (sc : Scale k H)
    (hp : 2*h=k+1) (hm : m≤k) (hx : k≤m*H)
    (hr : 3≤r) (ho : r%2=1) (hd : r ∣ k+1) (hrH : r≤H) :
    Nonempty (Model k m H h f) := by
  let R := mixed k H f
  let σ := label k f
  let w := majority R f
  have hs : binary σ := fun _ => vote_sign _
  have hw : binary w := majority_binary _ _
  have hk := sc.seven
  have hu := sc.large
  have hz := shorten safe
  have h0 : ∀ t : ℕ, t<m → (t:ZMod k) ∈ R :=
    fun t ht => initial safe (by omega) hm (by omega) ht
  have hb : (k:ℤ) ≤ (R.card:ℤ)*H := by
    exact_mod_cast hx.trans (Nat.mul_le_mul_right H (initial_size R hm h0))
  have he : (H:ℤ)^12 * errors k f (predict R σ w) ≤ 500*(k:ℤ)^2 :=
    predict_errors safe hk (by omega) sc.length hm hx
  have hg := errors_nonneg k f (predict R σ w)
  have ht := sc.word hm hx hg he (word_sum safe (by omega) hs hw hm h0)
  have ha := sc.pure hg (Nat.cast_nonneg (α:=ℤ) Rᶜ.card) he hrH
    (odd_total R hz (by omega) hs hw (by omega) ho hd)
  refine ⟨⟨R,σ,w,safe.sign,hs,hw,sc,hp,hx,hm,h0,ha,hb,
    mass_bound hz hk (by omega) sc.length,he,?_,?_⟩⟩
  · have hh := sc.mean (X:=badHalf w h) hb he ht (c:=1) zero_le_one
      (by rw [one_mul]; exact fault_cost R hz (by omega) hp hs hw)
    linarith only [hh,Nat.cast_nonneg (α:=ℤ) k]
  intro s hn
  have hh := sc.mean hb he ht (by positivity) (corr_cost R hz (by omega) hs hw hn)
  have hv : (k:ℤ) ≤ (k:ℤ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2≠0) k
  linarith only [hh,hv,sq_nonneg (k:ℤ)]

end Erdos176.Linear
