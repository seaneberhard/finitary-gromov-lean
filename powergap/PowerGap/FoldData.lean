/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-! Nested products with a fixed commutator. The distance used here
will be the Frobenius distance and the admissible ball uses operator norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Digits

variable {G I : Type*} [Group G]

def block (w : I → G) (φ : G → G) (K : ℕ) (i : I) (x : G) : G :=
  w i * (φ^[K]) x

def word (w : I → G) (φ : G → G) (K : ℕ) : (j : ℕ) → (Fin j → I) → G
  | 0, _ => 1
  | j+1, u => block w φ K (u 0) (word w φ K j (fun i => u i.succ))

/-- After k common commutators, the lower bound for the distance
is b a^k. The lower bound for the ratio of successive distances is b q^k. -/
def Bound (φ : G → G) (d : G → G → ℝ) (a b q : ℝ) (k : ℕ) (x y : G) : Prop :=
  b*a^k ≤ d x y ∧ b*q^k * d x y ≤ d (φ x) (φ y)

/-- The conditions checked separately for a commutator of rotations. -/
structure Hyp (w : I → G) (φ : G → G) (d : G → G → ℝ) (P : G → Prop)
    (a b q : ℝ) (K J : ℕ) : Prop where
  apos : 0 < a
  asmall : a ≤ 1
  bpos : 0 < b
  qpos : 0 ≤ q
  qsmall : q ≤ 1
  horizon : a ≤ b*q^(K*J)
  one : P 1
  step : ∀ {x}, P x → P (φ x)
  inside : ∀ i {x}, P x → P (block w φ K i x)
  start : ∀ {i j x y}, i ≠ j → P x → P y →
    Bound φ d a b q 0 (block w φ K i x) (block w φ K j y)
  left : ∀ i x y, d (w i*x) (w i*y) = d x y
  after : ∀ i x y, d (φ (w i*x)) (φ (w i*y)) = d (φ x) (φ y)
  convex : ∀ {x y}, P x → P y →
    q * d (φ x) (φ y)^2 ≤ d (φ (φ x)) (φ (φ y)) * d x y

variable {w : I → G} {φ : G → G} {d : G → G → ℝ} {P : G → Prop}
  {a b q : ℝ} {K J j k : ℕ} {x y : G}

namespace Hyp
variable (h : Hyp w φ d P a b q K J)

include h in
theorem holds (u : Fin j → I) : P (word w φ K j u) := by
  induction j with
  | zero => exact h.one
  | succ j ih =>
    rw [word]
    exact h.inside _ (ih _)

include h in
theorem step_bound (hk : k < K*J) (hx : P x) (hy : P y)
    (e : Bound φ d a b q k x y) :
    Bound φ d a b q (k+1) (φ x) (φ y) := by
  have hp : 0 < d x y := lt_of_lt_of_le (mul_pos h.bpos (pow_pos h.apos k)) e.1
  have low : a ≤ b*q^k := h.horizon.trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one h.qpos h.qsmall hk.le) h.bpos.le)
  have r := (mul_le_mul_of_nonneg_right low hp.le).trans e.2
  have hp' : 0 < d (φ x) (φ y) := (mul_pos h.apos hp).trans_le r
  constructor
  · calc
      b*a^(k+1) = a*(b*a^k) := by rw [pow_succ]; ring
      _ ≤ a*d x y := mul_le_mul_of_nonneg_left e.1 h.apos.le
      _ ≤ _ := r
  · apply le_of_mul_le_mul_right _ hp
    calc
      b*q^(k+1) * d (φ x) (φ y) * d x y =
          q*d (φ x) (φ y) * (b*q^k * d x y) := by rw [pow_succ]; ring
      _ ≤ q*d (φ x) (φ y) * d (φ x) (φ y) :=
        mul_le_mul_of_nonneg_left e.2 (mul_nonneg h.qpos hp'.le)
      _ = q*d (φ x) (φ y)^2 := by ring
      _ ≤ _ := h.convex hx hy

include h in
theorem iterate_bound (l : ℕ) (hl : k+l ≤ K*J) (hx : P x) (hy : P y)
    (e : Bound φ d a b q k x y) :
    P ((φ^[l]) x) ∧ P ((φ^[l]) y) ∧
      Bound φ d a b q (k+l) ((φ^[l]) x) ((φ^[l]) y) := by
  induction l with
  | zero => exact ⟨hx,hy,e⟩
  | succ l ih =>
    obtain ⟨px,py,f⟩ := ih (le_trans (Nat.le_succ _) hl)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨h.step px, h.step py, h.step_bound hl px py f⟩

include h in
theorem weaken (hk : j ≤ k) (e : Bound φ d a b q j x y) : Bound φ d a b q k x y := by
  have hp : 0 ≤ d x y := (mul_nonneg h.bpos.le (pow_nonneg h.apos.le j)).trans e.1
  constructor
  · exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one h.apos.le h.asmall hk) h.bpos.le).trans e.1
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h.qpos h.qsmall hk) h.bpos.le) hp).trans e.2

include h in
theorem pair (hj : j ≤ J) {u v : Fin j → I} (hne : u ≠ v) :
    Bound φ d a b q (K*j) (word w φ K j u) (word w φ K j v) := by
  induction j with
  | zero => exact (hne (funext fun i => Fin.elim0 i)).elim
  | succ j ih =>
    let s : Fin j → I := fun i => u i.succ
    let t : Fin j → I := fun i => v i.succ
    have hs := h.holds s
    have ht := h.holds t
    change Bound φ d a b q (K*(j+1)) (block w φ K (u 0) (word w φ K j s))
      (block w φ K (v 0) (word w φ K j t))
    by_cases hij : u 0 = v 0
    · have ne : s ≠ t := by
        intro he
        apply hne
        funext i
        exact Fin.cases hij (fun i => congrFun he i) i
      have hi := ih (Nat.le_of_succ_le hj) ne
      rw [hij, Nat.mul_succ]
      have z := (h.iterate_bound K (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left K hj)
        hs ht hi).2.2
      unfold Bound block
      rw [h.left,h.after]
      exact z
    · exact h.weaken (Nat.zero_le _) (h.start hij hs ht)

include h in
theorem size [Fintype I] {Z : Type*} [Fintype Z] (color : (Fin J → I) → Z)
    (same : ∀ u v, color u = color v → d (word w φ K J u) (word w φ K J v) < b*a^(K*J)) :
    Fintype.card I ^ J ≤ Fintype.card Z := by
  classical
  have inj : Function.Injective color := by
    intro u v e
    by_contra he
    exact (same u v e).not_ge (h.pair le_rfl he).1
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective color inj

end Hyp
end BGT.Gap.Power.Rotations.Digits
