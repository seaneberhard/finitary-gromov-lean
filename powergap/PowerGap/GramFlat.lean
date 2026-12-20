/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramCutoff
public import PowerGap.StableCover

/-! A captured exceptional space in a basis adapted to the scalar operators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 25000000

variable {I D E F L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {v : (I → D) → E} {T : E ⊗[ℝ] F} {ε : ℝ}

variable {t i h : ℕ} {big : 6000001 ≤ t}
  [Finite L] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}

open CutGram

def Prepared (b : OrthonormalBasis D ℝ E) (_a : Ready big i h s U J K) : Prop :=
  ∃ (Q : Submodule ℝ E) (q : Finset D), finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
    Aligned b q (forbidden J K Q) ∧ Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 1164960) (tower t 1164840)⁻¹ Q ∧
      Fixed (relatives s U) _root_.id (forbidden J K Q).starProjection (blockTrack t i h*tower t 1164975)

end Sketch
end BGT.Gap.Power.Rotations
