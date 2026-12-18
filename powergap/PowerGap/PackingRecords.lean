/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SampleSelection

/-! Iteration on subsets only. Each use of the recording maps has exactly the same length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}
variable {r : ℝ} {n : ℕ} {x : B → V}

variable {J : Type} {s : Finset B} {c : Finset J}
  {g : Batch A n → B → J} {z : J → V}

theorem Records.iterate (h : Records p T x g z r c s) (hc : c.Nonempty) (hs : s.Nonempty)
    (k : ℕ) (many : 3*(100000000*c.card)^k ≤ s.card) :
    ‖(Pool.uniform hs).avg x‖^2 + k*(r/4000000) ≤ 4*r := by
  induction k generalizing s with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact ((Pool.uniform hs).size x).trans ((Pool.uniform hs).bound h.size)
  | succ k ih =>
    have cp := hc.card_pos
    have pos : 0 < 100000000*c.card := by positivity
    have three : 3 ≤ s.card := (Nat.le_mul_of_pos_right _ (pow_pos pos (k+1))).trans many
    obtain ⟨a,ha,sub,card,hi⟩ := h.step hs three
    have b : 3*(100000000*c.card)^k ≤ a.card := by
      apply le_of_mul_le_mul_left _ pos
      rw [mul_comm _ (3*_ ),mul_assoc,← pow_succ]
      exact many.trans card
    have u := ih (h.restrict sub) ha b
    rw [Nat.cast_succ]
    linarith only [u,hi]

theorem Records.count (h : Records p T x g z r c s) (hc : c.Nonempty) :
    s.card < 3*(100000000*c.card)^16000001 := by
  by_contra! many
  have cp := hc.card_pos
  have hs := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) many)
  have b := h.iterate hc hs 16000001 many
  norm_num at b
  linarith only [sq_nonneg ‖(Pool.uniform hs).avg x‖,h.pos,b]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
