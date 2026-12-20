/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramApprox
public import PowerGap.GramDisplacement
public import PowerGap.GramVector

/-! The projected covariance inequalities at a prescribed order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

def Tested (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (H : ℕ) (ε : ℝ) (T : (I → D) → ℝ) :=
  ∀ S : Finset I, S.card ≤ H → ∀ i : S,
    pureCut q S T ≤ 8*links b J K (.inl i) (doubled q S T) + ε

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
