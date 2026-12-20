/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MomentBudget

/-! Partial rotations and the cardinality of the remaining slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 25000000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

structure Admissible (Q : Submodule ℝ E) (J K : E →L[ℝ] E) (V : Rot E) : Prop where
  left : J * op V = op V * J
  right : K * op V = op V * K
  fix : ∀ x ∈ Q, V x = x

theorem tail_card {I : Type} [Fintype I] [DecidableEq I] (j : I) :
    Fintype.card {i // i ≠ j} < Fintype.card I := by
  rw [Fintype.card_subtype,← card_univ]
  exact card_lt_card (filter_ssubset.mpr ⟨j,mem_univ _,by simp⟩)

end Sketch
end BGT.Gap.Power.Rotations
