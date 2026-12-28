/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.RiseExact
public import PowerGap.StridePacking
public import PowerGap.StrideUpgrade
public import PowerGap.StridePrior

/-! Reuse the first arbitrary cover result in the higher-dimensional packing argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

theorem refined_cover_unconditional :
    ∃ T : ℕ, 2000000000 ≤ T ∧ ∀ t ≥ T, RefinedCover t := by
  obtain ⟨Q,prior⟩ := stronger_prior
  exact refined_above earlier_exact prior (le_refl (2^100000))

theorem refined_output : ∃ Q, Prior Q 1176471 4176495 := by
  obtain ⟨T,big,p⟩ := refined_cover_unconditional
  exact ⟨T^24,refined_prior big p⟩

theorem refined_rotation :
    ∃ T : ℕ, 120000000 ≤ T ∧ ∀ t ≥ T,
      RotationPacking (2^(t^27188000)) (t^69329400) (2^(t^96517400)) :=
  rotation_of_refined_cover refined_cover_unconditional

end Front
end BGT.Gap.Power.Rotations
