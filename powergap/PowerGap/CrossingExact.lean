/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.PairedExact
public import PowerGap.CrossingPacking
public import PowerGap.CrossingUpgrade
public import PowerGap.CrossingPrior

/-! Pass the preceding estimate to the argument with a second interpolation test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

theorem crossing_cover_unconditional :
    ∃ T : ℕ, 2000000000 ≤ T ∧ ∀ t ≥ T, CrossingCover t := by
  obtain ⟨Q,prior⟩ := paired_output
  exact crossing_above earlier_exact prior (le_refl (2^100000))

theorem crossing_output : ∃ Q, Prior Q 1111112 4111134 := by
  obtain ⟨T,big,p⟩ := crossing_cover_unconditional
  exact ⟨T^25,crossing_prior big p⟩

theorem crossing_rotation :
    ∃ T : ℕ, 120000000 ≤ T ∧ ∀ t ≥ T,
      RotationPacking (2^(t^27188000)) (t^73407600) (2^(t^100595600)) :=
  rotation_of_crossing_cover crossing_cover_unconditional

end Front
end BGT.Gap.Power.Rotations
