/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandWaves

/-! Estimate each heavy band by its mass in the peaks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}


variable [Nontrivial E]

theorem band_nonnegative (s : WaveGrid N m h k ρ) (i : ℕ)
    (v : b ∈ bandIds (angleBand Y)) :
    0 ≤ dR (bandSpace Y b)*wave N m ρ (bandSpin Y b) i := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  exact mul_nonneg dR_pos.le (wave_bounds s _ i).1

theorem band_focus (s : WaveGrid N m h k ρ) (l : k ≤ finrank ℝ E)
    (v : b ∈ bandIds (angleBand Y)) (p : 256*dR E ≤ k*dR (bandSpace Y b)) :
    (N:ℝ)*k ≤ 256*m*∑ i ∈ peaks N m ρ Y, wave N m ρ (bandSpin Y b) i := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  apply wave_focus s _ _ (band_large v s.pos l)
  intro i _ good
  have u := (single_le_sum (fun _ w => band_nonnegative s i w) v).trans_eq
    (band_average Y N m ρ i)
  apply le_of_mul_le_mul_left _ (dR_pos (E := bandSpace Y b))
  linarith only [u,mul_le_mul_of_nonneg_left good (dR_pos (E := E)).le,p]

end Front
end BGT.Gap.Power.Rotations
