/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SampleCost

/-! A movement bound for a tensor gives a commutator bound for its marginal. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 25000000
variable {X I D E : Type} [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {t i h : ℕ} {big : 6000001 ≤ t}
  {L : Type} [Finite L] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}
  {J K : E →L[ℝ] E}

def moves {Y : Type} (s : Finset Y) (A : Y → Rot E) (v : X → E) (ε : ℝ) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (c : OrthonormalBasis X ℝ F),
    ∀ y ∈ s, ∃ W : Rot F, 2*‖pack c v-congrIsometry (A y) W (pack c v)‖ ≤ ε

omit [DecidableEq (Rot E)] in
theorem moves.comm {Y : Type} {u : Finset Y} {A : Y → Rot E} {v : X → E} {ε : ℝ}
    (a : moves u A v ε) (norm : ∑ x, ‖v x‖^2 ≤ 1) :
    Fixed u A (mat (raw v)) ε := by
  intro y hy
  obtain ⟨F,_,_,_,b,z⟩ := a
  obtain ⟨W,q⟩ := z y hy
  rw [← pack_cov b]
  refine (marginal_comm ?_ (A y) W).trans q
  apply le_of_sq_le_sq _ zero_le_one
  rwa [pack_norm,one_pow]

end Sketch
end BGT.Gap.Power.Rotations
