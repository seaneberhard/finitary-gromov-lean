/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontExactBand

/-! Band dimension and the normalized trace of the exact restriction. -/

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


theorem size_band (Y : Rot E) (b : Set ℝ) :
    dR (bandSpace Y b) = ((bandSet (angleBand Y) b).card : ℝ) := by
  rw [dR,bandSpace,axis_rank]

theorem alive_band (v : b ∈ bandIds (angleBand Y)) : Nontrivial (bandSpace Y b) := by
  have s : 0 < (bandSet (angleBand Y) b).card := by
    obtain ⟨i,_,e⟩ := mem_image.mp v
    exact card_pos.mpr ⟨i,(band_point _ _ _).mpr e⟩
  have v : 0 < finrank ℝ (bandSpace Y b) := by rw [bandSpace,axis_rank]; exact s
  exact finrank_pos_iff.mp v

variable [Nontrivial E]

def bandSpin (Y : Rot E) (b : Set ℝ) : Rot (bandSpace Y b) :=
  Classical.choose (band_exact dR_pos Y b)

theorem band_moment (v : b ∈ bandIds (angleBand Y)) (n : ℕ) :
    realTr ((bandSpace Y b).starProjection*op (Y^n)) =
      dR (bandSpace Y b) * tau (op ((bandSpin Y b)^n)) := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  rw [bandSpin,shadow_realTr (Classical.choose_spec (band_exact dR_pos Y b)),tau_eq,
    ← mul_assoc,mul_inv_cancel₀ dR_pos.ne',one_mul]

end Front
end BGT.Gap.Power.Rotations
