/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RayTrial

/-! Bounds for the cross term and the cost of restricting the conditional mean. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

variable {a b c : Finset (Rot E)} {D M T : E →L[ℝ] E} {X Y Z : Rot E}
  {δ ε l u r v : ℝ}

theorem ray_error {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X Y : H} {m p : ℝ} (mp : 0 ≤ m) (pp : 0 ≤ p)
    (small : 10^10*(m+p)^2 ≤ m) (z : ‖X‖^2 ≤ 4*m*(m+p)) (f : ‖Y‖^2 ≤ m+p) :
    2*⟪X,Y⟫ ≤ m/20000 := by
  refine (mul_le_mul_of_nonneg_left (real_inner_le_norm X Y) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  have l := mul_le_mul z f (sq_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right small mp,l,sq_nonneg m]

theorem ray_cross_bound (h : a.Nonempty) (P : Submodule ℝ E)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (rayMean P a*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P)) :
    (2-1/20000)*rayScore P a ≤ 𝔼 p ∈ a ×ˢ a, rayTest P a U p := by
  have f := (ray_frame_right ((adjoint.norm_map _).le.trans (small_rotMean h))
    (rotMean a*op U))
  rw [frame_right] at f
  have z := ray_error (sq_nonneg _) ((sq_nonneg _).trans (ray_ratio P)) small mix
    (f.trans (ray_score_cost P h))
  rw [ray_test_mean P h]
  unfold rayScore
  linarith only [z]

theorem ray_shift_error (h : b.Nonempty) (P : Submodule ℝ E) (Z : Rot E)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (P.starProjection*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P)) :
    2*⟪frame (rotMean b*P.starProjection),frame (shifted (rayMean P a) U Z)⟫ ≤
      rayScore P a/20000 := by
  let N := rayMean P a
  have eq : ‖frame (shifted N U Z*P.starProjection)‖^2 =
      ‖frame (P.starProjection*op U*adjoint N)‖^2 := by
    rw [shifted,mul_assoc,mul_assoc,frame_left,← ray_frame_adjoint (N*(op U⁻¹*P.starProjection)),
      transpose_mul,transpose_mul,proj_adj,adj_op_inv,inv_inv]
  have b' := (ray_frame_left (small_rotMean h) _).trans (ray_ratio P)
  have v := ray_error (sq_nonneg ‖frame N‖) ((sq_nonneg _).trans (ray_ratio P)) small
    (eq.le.trans mix) (b'.trans (le_add_of_nonneg_left (sq_nonneg ‖frame N‖)))
  have l : P.starProjection*P.starProjection = P.starProjection := by
    ext x
    exact starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _)
  rw [real_inner_comm,ray_project,mul_assoc,l] at v
  exact v

end Sketch
end BGT.Gap.Power.Rotations
