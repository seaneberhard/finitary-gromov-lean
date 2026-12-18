/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DimensionTransfer
public import PowerGap.RotationTheorem

/-! The packing bound at every integer t ≥ 600001. Keeping the rounding constants explicit will give an explicit growth coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Rotations Rotations.Sketch

theorem exclude_ready (t : ℕ) : ¬ ReadyBlock t := fun b =>
  no_single t (single_obstruction (mean_obstruction (weak_obstruction
    (counting_block (design_block b)))))

set_option exponentiation.threshold 600000 in
theorem packing_exact (t : ℕ) (ht : 600001 ≤ t) :
    RotationPacking (2^(t^285000)) (t^300000) (2^(t^(300000+299970))) :=
  packing_of_expansion (strong ht) (strong_fine ht) (no_ready ht (exclude_ready t))

/-- The rational endpoint. -/
def endpoint : ℝ := 1 + (300000:ℝ)/299970

theorem endpoint_gt : 2 < endpoint := by norm_num [endpoint]

theorem endpoint_eq : endpoint = 2 + 1/9999 := by norm_num [endpoint]

theorem endpoint_improves : 2 + 1/10000 < endpoint := by norm_num [endpoint]

/-- A dimension multiplier ensuring the least rounding parameter is large enough. -/
def initialDim : ℕ := 2000000000 + 600001^300000

def initialLevel : ℕ := 4*initialDim^2

theorem initialDim_large : 2000000000 ≤ initialDim :=
  Nat.le_add_right _ _

theorem four_square_large {n : ℕ} (h : 2000000000 ≤ n) : 100 ≤ 4*n^2 := by
  have a := Nat.le_self_pow (by decide : 2 ≠ 0) n
  omega

theorem initialLevel_large : 100 ≤ initialLevel :=
  four_square_large initialDim_large

def commonCoefficient : ℝ := coefficient initialLevel endpoint

theorem commonCoefficient_small : commonCoefficient < 1/2 :=
  (coefficient_small initialLevel_large
    (by linarith only [endpoint_gt] : 1 ≤ endpoint)).trans_lt (by norm_num)

universe u

theorem endpoint_certificate : Certificate.{u} endpoint commonCoefficient := by
  have h := Fractional.levels (E := 299970) (D := 300000) (H := 285000)
    (T := 600001) (N := initialDim) (by decide) (by decide) (by decide) (by decide)
    (by decide) (Nat.le_add_left _ _) initialDim_large packing_exact
  exact h.certificate initialLevel_large (by positivity) (by norm_num)

end BGT.Gap.Power
