/- Growth project. The starting estimate for orbit exclusion.
   Apache-2.0. -/
module
public import PowerGap.UniformDirect
public import PowerGap.ClosingOrbitExclusion

@[expose] public noncomputable section
namespace Growth.Uniform
open BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front
open BGT.Gap.Power.Rotations.Sketch
open Finset Module
universe w

theorem known : Pilot Closing.Sketch.divisorBase :=
  fun _ p _ q => Closing.Sketch.uniform_packing p q le_rfl

theorem reduction_to_one_block (seed : Covers 27188000 74767000)
    (single : Single) (m : ℕ) : Both.{w} (4-1/(8*2^m:ℝ)) :=
  core known seed single m

end Growth.Uniform
end
