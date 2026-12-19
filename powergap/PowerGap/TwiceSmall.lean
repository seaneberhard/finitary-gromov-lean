/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwiceSpread

/-! Every low-rank projection is small after one flat cut and one harmonic projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}


variable {m : ℝ}

theorem TwiceSpread.low_rank (a : TwiceSpread L l m r) (bound : finrank ℝ Q ≤ r)
    (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2) :
    m*‖firstOp Q.starProjection W‖ ≤ 1/20 := by
  have p : 0 ≤ m := (by norm_num : (0:ℝ) ≤ 100).trans a.large
  refine (mul_le_mul_of_nonneg_left (first_rank Q W) p).trans ?_
  have k := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr bound))
    (by positivity : 0 ≤ 40*m)).trans a.thin
  linarith only [mul_le_mul_of_nonneg_right k (norm_nonneg (mat W)),flat]

theorem TwiceSpread.initial (a : TwiceSpread L l m r) (rank : finrank ℝ P ≤ r)
    (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1) (hw : W = firstOp Pᗮ.starProjection Z)
    (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2)
    (bound : finrank ℝ Q ≤ r) :
    ‖L.starProjection W‖ ≤ 1/1000 ∧
    m*‖firstOp Q.starProjection (Lᗮ.starProjection W)‖ ≤ 1/10 := by
  have p : 0 ≤ m := (by norm_num : (0:ℝ) ≤ 100).trans a.large
  have y := a.pair rank hz hw rfl
  have k : m*‖L.starProjection W‖ ≤ 1/20 :=
    y.trans (div_le_div_of_nonneg_right ((first_contract P Z).trans norm) (by norm_num))
  constructor
  · linarith only [k,mul_le_mul_of_nonneg_right a.large (norm_nonneg (L.starProjection W))]
  rw [L.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,first_sub]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) p).trans ?_
  rw [mul_add]
  exact (add_le_add (a.low_rank bound flat)
    ((mul_le_mul_of_nonneg_left (first_contract _ _) p).trans k)).trans (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations
