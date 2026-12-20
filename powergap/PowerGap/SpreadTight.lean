/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpreadPeak
public import PowerGap.StepDefect

/-! On a high direction, comparing the two original letters only costs their compression. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]

def twin (U V : Rot E) := (1/2:ℝ) • (op (U⁻¹*V)-1)

def RecordedPair [FiniteDimensional ℝ E] (P : Submodule ℝ E) (U V : Rot E) (δ : ℝ) : Prop :=
  ∀ x ∈ P, ‖P.starProjection (U x)-P.starProjection (V x)‖ ≤ δ*‖x‖

theorem twin_norm (U V : Rot E) (x : E) :
    ‖twin U V x‖ = 1/2*‖U x-V x‖ := by
  change ‖(1/2:ℝ) • ((U⁻¹*V) x-x)‖ = _
  rw [norm_smul,Real.norm_of_nonneg (by norm_num),← U.norm_map ((U⁻¹*V) x-x),
    map_sub,show (U⁻¹*V) x = U.symm (V x) from rfl,U.apply_symm_apply,norm_sub_rev]

variable [FiniteDimensional ℝ E]

theorem little_tail (u : ‖Pᗮ.starProjection (U x)‖ ≤ δ)
    (h : ‖Pᗮ.starProjection x‖ ≤ δ) :
    ‖U x - P.starProjection (U (P.starProjection x))‖ ≤ 2*δ := by
  have a (y : E) : y - P.starProjection y = Pᗮ.starProjection y :=
    sub_eq_of_eq_add' (starProjection_add_starProjection_orthogonal (K := P) y).symm
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.starProjection (U x)) _).trans ?_
  rw [a,← map_sub,← map_sub,a,two_mul]
  exact add_le_add u ((P.norm_starProjection_apply_le _).trans
    ((U.norm_map _).le.trans h))

theorem twin_small (dp : 0 ≤ δ) (ds : δ ≤ 1/100) (pair : RecordedPair P U W δ)
    (nx : ‖x‖ = 1) (h : ‖Pᗮ.starProjection x‖ ≤ δ)
    (u : ‖Pᗮ.starProjection (U x)‖ ≤ δ) (w : ‖Pᗮ.starProjection (W x)‖ ≤ δ) :
    ‖twin U W x‖^2 ≤ δ := by
  let y := P.starProjection x
  have m := (pair y (P.starProjection_apply_mem _)).trans
    ((mul_le_mul_of_nonneg_left ((P.norm_starProjection_apply_le _).trans nx.le) dp).trans_eq (mul_one _))
  have z := norm_sub_le_norm_sub_add_norm_sub (U x) (P.starProjection (U y)) (W x)
  have z' := norm_sub_le_norm_sub_add_norm_sub (P.starProjection (U y)) (P.starProjection (W y)) (W x)
  have a := little_tail u h
  have b := little_tail w h
  rw [norm_sub_rev (W x)] at b
  have f : ‖twin U W x‖ ≤ 3*δ := by
    rw [twin_norm]
    unfold y at *
    linarith only [z,z',a,b,m,dp]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) f 2,mul_le_mul_of_nonneg_right ds dp,dp]
end Sampling

end Sketch
end BGT.Gap.Power.Rotations
