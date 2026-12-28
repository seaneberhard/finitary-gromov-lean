/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapRepeat
public import PowerGap.RampPacking
public import PowerGap.RampUpgrade
public import PowerGap.RampPrior

/-! Reuse the first arbitrary cover result in the higher-dimensional packing argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

theorem broad_unconditional :
    ∃ T : ℕ, 2000000000 ≤ T ∧ ∀ t ≥ T, Broad t := by
  obtain ⟨Q,prior⟩ := prior_improved
  exact larger_above earlier_exact prior (le_refl (2^100000))

theorem higher_prior : ∃ Q, Prior Q 1227273 4227298 := by
  obtain ⟨T,big,p⟩ := broad_unconditional
  exact ⟨T^23,larger_prior big p⟩

theorem larger_rotation :
    ∃ T : ℕ, 120000000 ≤ T ∧ ∀ t ≥ T,
      RotationPacking (2^(t^27188000)) (t^66459580) (2^(t^93647590)) :=
  rotation_of_broad broad_unconditional

end Front
end BGT.Gap.Power.Rotations
