/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandSpin

/-! The diagonal entries of a band projection distinguish the band exactly. -/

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


theorem band_entry (Y : Rot E) (b : Set ℝ) (i : Fin (finrank ℝ E)) :
    cosWeight (angleBasis Y) (bandSpace Y b) i = if angleBand Y i = b then 1 else 0 := by
  unfold cosWeight bandSpace
  split
  · rename_i e
    subst b
    rw [starProjection_eq_self_iff.mpr (band_axis (angleBasis Y) (angleBand Y) i),
      real_inner_self_eq_norm_sq,(angleBasis Y).orthonormal.norm_eq_one,one_pow]
  · rename_i e
    rw [(starProjection_apply_eq_zero_iff _).mpr
      (band_orthogonal (angleBasis Y) (angleBand Y) e (band_axis _ _ i)),inner_zero_left]

theorem band_self_mass (Y : Rot E) (b : Set ℝ) :
    bandMass (angleBand Y) (cosWeight (angleBasis Y) (bandSpace Y b)) b =
      dR (bandSpace Y b) := by
  rw [size_band,bandMass]
  calc
    _ = ∑ _ ∈ bandSet (angleBand Y) b, (1:ℝ) := sum_congr rfl fun i hi => by
      rw [band_entry]
      simp only [(band_point _ _ _).mp hi,↓reduceIte]
    _ = _ := by simp

theorem band_trace_total (Y : Rot E) (n : ℕ) :
    ∑ b ∈ bandIds (angleBand Y), realTr ((bandSpace Y b).starProjection*op (Y^n)) =
      realTr (op (Y^n)) := by
  have a := cos_weight_power (angle_diag Y) (⊤ : Submodule ℝ E) n
  rw [starProjection_top,show ContinuousLinearMap.id ℝ E = 1 from rfl,one_mul] at a
  simp_rw [cos_weight_power (angle_diag Y),band_entry]
  rw [sum_comm,a]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul]
  simp [band_mem,cosWeight,starProjection_top,(angleBasis Y).orthonormal.norm_eq_one]

end Front
end BGT.Gap.Power.Rotations
