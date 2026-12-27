/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandPeaks

/-! Sum the heavy band estimate without losing a factor for the number of bands. -/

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


variable [Nontrivial E] {r : ℕ}

theorem peak_mass (s : WaveGrid N m h k ρ) (Y : Rot E) (l : k ≤ finrank ℝ E)
    (p : 256*dR E ≤ (k:ℝ)*r) :
    (N:ℝ)*k*(bandLoss (angleBand Y) r).card ≤
      256*m*(dR E * ∑ i ∈ peaks N m ρ Y, wave N m ρ Y i) := by
  have a (b : Set ℝ) (v : b ∈ bandIds (angleBand Y)) :
      (N:ℝ)*k*(if r < (bandSet (angleBand Y) b).card then
        ((bandSet (angleBand Y) b).card:ℝ) else 0) ≤
        256*m*∑ i ∈ peaks N m ρ Y, dR (bandSpace Y b)*wave N m ρ (bandSpin Y b) i := by
    split
    · rename_i u
      have g : (r:ℝ) ≤ dR (bandSpace Y b) := by rw [size_band];exact_mod_cast u.le
      have o := band_focus s l v (p.trans (mul_le_mul_of_nonneg_left g (by positivity)))
      rw [← mul_sum,← size_band]
      have : Nontrivial (bandSpace Y b) := alive_band v
      linarith only [mul_le_mul_of_nonneg_right o (dR_pos (E := bandSpace Y b)).le]
    rw [mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => band_nonnegative s i v)
  have u := sum_le_sum a
  rw [← mul_sum,← band_loss_sum,← mul_sum,sum_comm (s := bandIds (angleBand Y))] at u
  simp_rw [band_average] at u
  rwa [← mul_sum] at u

end Front
end BGT.Gap.Power.Rotations
