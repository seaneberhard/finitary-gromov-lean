/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CrossingExact
public import PowerGap.CadencePacking
public import PowerGap.CadenceUpgrade
public import PowerGap.CadencePrior

/-! Pass the preceding estimate to the proof using Fourier cancellation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

theorem cadence_cover_unconditional :
    ∃ T : ℕ, 2000000000 ≤ T ∧ ∀ t ≥ T, CadenceCover t := by
  obtain ⟨Q,prior⟩ := crossing_output
  exact cadence_above earlier_exact prior (le_refl (2^100000))

theorem cadence_output : ∃ Q, Prior Q 1090910 4090931 := by
  obtain ⟨T,big,p⟩ := cadence_cover_unconditional
  exact ⟨T^25,cadence_prior big p⟩

theorem cadence_rotation :
    ∃ T : ℕ, 120000000 ≤ T ∧ ∀ t ≥ T,
      RotationPacking (2^(t^27188000)) (t^74767000) (2^(t^101955000)) :=
  rotation_of_cadence_cover cadence_cover_unconditional

end Front
end BGT.Gap.Power.Rotations
