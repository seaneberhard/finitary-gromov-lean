/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapPrior
public import PowerGap.CapExact

/-! An input for iterating the spectral argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

theorem prior_improved : ∃ Q, Prior Q 1285715 4285740 := by
  obtain ⟨T,big,p⟩ := covered_unconditional
  exact ⟨T^22,covered_to_prior big p⟩

end Front
end BGT.Gap.Power.Rotations
