/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.RampExact
public import PowerGap.RisePacking
public import PowerGap.RiseUpgrade
public import PowerGap.RisePrior

/-! Reuse the first arbitrary cover result in the higher-dimensional packing argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

theorem extended_cover_unconditional :
    ∃ T : ℕ, 2000000000 ≤ T ∧ ∀ t ≥ T, ExtendedCover t := by
  obtain ⟨Q,prior⟩ := higher_prior
  exact extended_above earlier_exact prior (le_refl (2^100000))

theorem stronger_prior : ∃ Q, Prior Q 1195220 4195244 := by
  obtain ⟨T,big,p⟩ := extended_cover_unconditional
  exact ⟨T^23,extended_prior big p⟩

theorem extended_rotation :
    ∃ T : ℕ, 120000000 ≤ T ∧ ∀ t ≥ T,
      RotationPacking (2^(t^27188000)) (t^68241880) (2^(t^95429880)) :=
  rotation_of_extended_cover extended_cover_unconditional

end Front
end BGT.Gap.Power.Rotations
