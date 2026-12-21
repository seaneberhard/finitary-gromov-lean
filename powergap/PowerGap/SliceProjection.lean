/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceNormal

/-! A product costs only the two restricted norms on its compressed corner. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

def innerCorner (P : Submodule ℝ E) (M : E →L[ℝ] E) :=
  P.starProjection*M*P.starProjection

theorem innerCorner_sub (P : Submodule ℝ E) (A B : E →L[ℝ] E) :
    innerCorner P (A-B) = innerCorner P A - innerCorner P B := by
  rw [innerCorner,innerCorner,innerCorner,mul_sub,sub_mul]

theorem innerCorner_add (P : Submodule ℝ E) (A B : E →L[ℝ] E) :
    innerCorner P (A+B) = innerCorner P A + innerCorner P B := by
  rw [innerCorner,innerCorner,innerCorner,mul_add,add_mul]

theorem innerCorner_norm (P : Submodule ℝ E) (A : E →L[ℝ] E) : ‖innerCorner P A‖ ≤ ‖A‖ := by
  unfold innerCorner
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) P.starProjection_norm_le).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le)))

theorem SliceNorm.restrict (a : SliceNorm P A w) (p : 0 ≤ w) : ‖A*P.starProjection‖ ≤ w := by
  refine opNorm_le_bound _ p fun x => ?_
  exact (a _ (P.starProjection_apply_mem x)).trans
    (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le _) p)

theorem SliceNorm.cross (a : SliceNorm P (adjoint A) r) (b : SliceNorm P B w)
    (p : 0 ≤ r) (q : 0 ≤ w) : ‖innerCorner P (A*B)‖ ≤ r*w := by
  have z : ‖P.starProjection*A‖ ≤ r := by
    rw [← adjoint.norm_map (P.starProjection*A),transpose_mul]
    have e : adjoint P.starProjection = P.starProjection := by
      ext x
      apply ext_inner_right ℝ
      intro y
      rw [adjoint_inner_left,inner_starProjection_left_eq_right]
    rw [e]
    exact a.restrict p
  rw [innerCorner,← mul_assoc,mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul z (b.restrict q) (norm_nonneg _) p)

end Sketch
end BGT.Gap.Power.Rotations
