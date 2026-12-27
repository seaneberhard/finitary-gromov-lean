/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandWeight

/-! The rotation on each band has a large Fourier second moment. -/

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

theorem band_large (v : b ∈ bandIds (angleBand Y)) (p : 0 < k) (l : k ≤ finrank ℝ E) :
    (k:ℝ) ≤ 8*∑ n ∈ range k, tau (op ((bandSpin Y b)^n)) ^ 2 := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  have a : 1 ≤ dR E := by unfold dR;exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  have u := band_square_trace (angle_diag Y) (bandSpace Y b) p (angle_band_near a l)
  have f := single_le_sum (f := fun c => bandMass (angleBand Y)
    (cosWeight (angleBasis Y) (bandSpace Y b)) c ^ 2) (fun _ _ => sq_nonneg _) v
  rw [band_self_mass] at f
  have z := (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) k)).trans u
  simp_rw [band_moment v,mul_pow] at z
  rw [← mul_sum] at z
  apply le_of_mul_le_mul_left _ (pow_pos (dR_pos (E := bandSpace Y b)) 2)
  linarith only [z]

end Front
end BGT.Gap.Power.Rotations
