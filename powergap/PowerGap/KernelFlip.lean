/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.KernelShift

/-! Extract the component on the good subspace by applying one field-line reflection. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

theorem kernel_flip (s : ScalarList J K) (p : P = forbidden J K Q) (x : E) :
    ∃ V : Rot E, Admissible Q J K V ∧ x - V⁻¹ x = (2:ℝ) • Pᗮ.starProjection x := by
  subst P
  let P := forbidden J K Q
  let z := Pᗮ.starProjection x
  have h : z ∈ Pᗮ := Pᗮ.starProjection_apply_mem _
  let V := negateOn (fieldLine J K z)
  have o := CutGram.full_line s h
  have a : V (P.starProjection x) = P.starProjection x :=
    negateOn_fix (perp_symmetry o (P.starProjection_apply_mem _))
  have b : V z = -z := negateOn_flip (fieldLine_self _ _ _)
  refine ⟨V,field_sign s (field_free s h),?_⟩
  have v : x = P.starProjection x + z :=
    (starProjection_add_starProjection_orthogonal (K := P) x).symm
  rw [show V⁻¹ = V from negateOn_inv _]
  change x - V x = (2:ℝ) • z
  calc
    x - V x = (P.starProjection x + z) - V (P.starProjection x + z) := congrArg (fun y => y - V y) v
    _ = _ := by rw [map_add,a,b,two_smul];abel

omit [FiniteDimensional ℝ E] in
theorem kernel_diff (law : Law E) (A : E →L[ℝ] E) {u v w : E}
    (p : u-v = (2:ℝ) • w) :
    2*law.mean (fun U => ‖A (U⁻¹ w)‖^2) ≤
      law.mean (fun U => ‖A (U⁻¹ u)‖^2) + law.mean (fun U => ‖A (U⁻¹ v)‖^2) := by
  rw [← Law.mean_add,← expect_scale]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (law.pos _ hi)
  have q := norm_sub_le (A (i.2⁻¹ u)) (A (i.2⁻¹ v))
  rw [← map_sub,← map_sub,p,map_smul,map_smul,norm_smul,Real.norm_of_nonneg (by norm_num)] at q
  linarith only [pow_le_pow_left₀ (by positivity) q 2,
    sq_nonneg (‖A (i.2⁻¹ u)‖-‖A (i.2⁻¹ v)‖)]

end Sketch
end BGT.Gap.Power.Rotations
