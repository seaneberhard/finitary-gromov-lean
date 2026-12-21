/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkGrid
public import PowerGap.DiscPhases

/-! The roots of unity form a sampling grid. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Bulk
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem cycle_grid (p : 0 < N) : Grid N (Disc.phase N) := by
  refine ⟨Disc.phase_norm p,?_,fun _ _ i j => Disc.phase_sum i j⟩
  intro k kp h
  simpa [kp.ne'] using Disc.phase_sum h p

end BGT.Gap.Power.Rotations.Sketch.Bulk
