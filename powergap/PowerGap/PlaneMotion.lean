/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ForcedEnergy

/-! Rotate two independent standard vectors through an angle. Position and velocity remain independent standard vectors at every time. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable {a b c d r s : ℝ} {x y z w : F}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable {f : F → F} {p : F → ℝ} {u v : ℝ}

def spinPair (u : ℝ) (z : F × F) :=
  linearPair (cos u) (sin u) (-sin u) (cos u) z

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spin_cont (u : ℝ) : Continuous (spinPair (F := F) u) := linearPair_cont

theorem spin_law (u : ℝ) : MeasurePreserving (spinPair u) (twins F) (twins F) := by
  refine ⟨(spin_cont _).measurable,gaussian_rot F ?_ ?_ (by ring)⟩
  · linarith only [Real.sin_sq_add_cos_sq u]
  · rw [neg_sq,Real.sin_sq_add_cos_sq]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spin_zero (z : F × F) : (spinPair 0 z).1 = z.1 := by simp [spinPair,linearPair]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spin_end (z : F × F) : (spinPair (Real.pi/2) z).1 = z.2 := by simp [spinPair,linearPair]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spin_add (u v : ℝ) (z : F × F) :
    (spinPair (u+v) z).1 = cos v • (spinPair u z).1 + sin v • (spinPair u z).2 := by
  simp only [spinPair,linearPair,Real.cos_add,Real.sin_add]
  module

theorem spin_cos (u : ℝ) : 0 ≤ 1-cos u ∧ 1-cos u ≤ u^2 := by
  have h := Real.cos_two_mul' (u/2)
  rw [show 2*(u/2) = u by ring] at h
  have s := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs : |sin (u/2)| ≤ |u/2|) 2
  rw [sq_abs,sq_abs] at s
  constructor
  · exact sub_nonneg.mpr (Real.cos_le_one _)
  · linarith only [h,s,Real.sin_sq_add_cos_sq (u/2),sq_nonneg u]

end Sketch
end BGT.Gap.Power.Rotations
