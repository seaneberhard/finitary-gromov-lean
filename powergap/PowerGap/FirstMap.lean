/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProjectionCapture

/-! Applying an operator in the first slot. Estimates for low rank projections and flat complements. -/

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
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {D : E →L[ℝ] E} {θ ε : ℝ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

def firstOp (D : E →L[ℝ] G) (T : E ⊗[ℝ] F) := vec (D.comp (mat T))

theorem first_apply (D : E →L[ℝ] G) (T : E ⊗[ℝ] F) (y : F) :
    mat (firstOp D T) y = D (mat T y) := by rw [firstOp,mat_vec,comp_apply]

theorem first_mul (A B : E →L[ℝ] E) (T : E ⊗[ℝ] F) :
    firstOp (A*B) T = firstOp A (firstOp B T) := by
  apply mat_injective
  ext x
  simp only [first_apply]
  rfl

theorem first_sub (D : E →L[ℝ] E) (T W : E ⊗[ℝ] F) :
    firstOp D (T-W) = firstOp D T - firstOp D W := by
  apply mat_injective
  ext x
  simp only [first_apply,map_sub,sub_apply]

theorem first_orth (P : Submodule ℝ E) (T : E ⊗[ℝ] F) :
    firstOp Pᗮ.starProjection T = T-firstOp P.starProjection T := by
  apply mat_injective
  ext x
  rw [first_apply,map_sub,sub_apply,first_apply,P.starProjection_orthogonal,sub_apply]
  rfl

theorem first_move (P : Submodule ℝ E) (T W : E ⊗[ℝ] F) :
    ⟪firstOp P.starProjection T,W⟫ = ⟪T,firstOp P.starProjection W⟫ := by
  rw [pair_inner (stdOrthonormalBasis ℝ F),pair_inner (stdOrthonormalBasis ℝ F)]
  simp only [first_apply,inner_starProjection_left_eq_right]

theorem first_norm (T : E ⊗[ℝ] F) (D : E →L[ℝ] G) : ‖firstOp D T‖ ≤ ‖D‖ * ‖T‖ := by
  let b := stdOrthonormalBasis ℝ F
  apply le_of_sq_le_sq _ (by positivity)
  rw [pair_norm b,mul_pow,pair_norm b,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [first_apply,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm _) _

theorem first_contract (P : Submodule ℝ E) (T : E ⊗[ℝ] F) :
    ‖firstOp P.starProjection T‖ ≤ ‖T‖ :=
  (first_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le)

theorem first_adjoint (P : Submodule ℝ E) (T : E ⊗[ℝ] F) (x : E) :
    adjoint (mat (firstOp P.starProjection T)) x = adjoint (mat T) (P.starProjection x) := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left,adjoint_inner_left,first_apply,inner_starProjection_left_eq_right]

theorem first_rank (P : Submodule ℝ E) (T : E ⊗[ℝ] F) :
    ‖firstOp P.starProjection T‖ ≤ √(finrank ℝ P : ℝ)*‖mat T‖ := by
  have eq : commIsometry ℝ E F (firstOp P.starProjection T) =
      firstOp (adjoint (mat T)) (vec P.starProjection) := by
    apply mat_injective
    ext x
    rw [mat_swap,first_adjoint,first_apply,mat_vec]
  rw [← (commIsometry ℝ E F).norm_map (firstOp P.starProjection T),eq]
  apply (first_norm _ _).trans
  rw [adjoint.norm_map,mul_comm]
  have k := rows_bound P (1 : E →L[ℝ] E)
  rw [mul_one] at k
  have q : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun x => by simp)
  exact mul_le_mul_of_nonneg_right (k.trans (mul_le_of_le_one_right (by positivity) q)) (norm_nonneg _)

theorem first_flat (p : 0 ≤ θ) (h : Below (marginal T) P θ) :
    ‖mat (firstOp Pᗮ.starProjection T)‖ ≤ √θ := by
  rw [← adjoint.norm_map (mat _)]
  apply opNorm_le_bound _ (by positivity)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [first_adjoint,← marginal_sq,mul_pow,sq_sqrt p]
  exact (h _ (Pᗮ.orthogonalProjectionOnto x).prop).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (Pᗮ.norm_starProjection_apply_le x) _) p)

theorem first_difference (A B : E →L[ℝ] E) (T : E ⊗[ℝ] F) :
    firstOp (A-B) T = firstOp A T - firstOp B T := by
  apply mat_injective
  ext x
  simp only [first_apply,map_sub,sub_apply]

theorem first_sum (D : E →L[ℝ] E) (T W : E ⊗[ℝ] F) :
    firstOp D (T+W) = firstOp D T + firstOp D W := by
  apply mat_injective
  ext x
  simp only [first_apply,map_add,add_apply]

theorem first_interchange (D : E →L[ℝ] E) (V : Rot E) (U : Rot F) (T : E ⊗[ℝ] F) :
    firstOp D (congrIsometry V U T)-congrIsometry V U (firstOp D T) =
      firstOp (D*op V-op V*D) (congrIsometry (1 : Rot E) U T) := by
  apply mat_injective
  ext x
  obtain ⟨y,rfl⟩ := U.surjective x
  rw [map_sub,sub_apply,first_apply,mat_action,mat_action,first_apply,first_apply,
    mat_action,sub_apply]
  rfl

theorem first_displace (P : Submodule ℝ E) (V : Rot E) (U : Rot F) (T : E ⊗[ℝ] F) :
    ‖firstOp P.starProjection T - congrIsometry V U (firstOp P.starProjection T)‖ ≤
    ‖T - congrIsometry V U T‖ + commError P.starProjection V * ‖T‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (firstOp P.starProjection (congrIsometry V U T)) _).trans
  rw [← first_sub,first_interchange]
  exact add_le_add (first_contract _ _) ((first_norm _ _).trans_eq
    (by rw [LinearIsometryEquiv.norm_map]; rfl))

theorem first_capture {I : Type} {s : Finset I} {U : I → Rot E} {r : ℕ} {δ : ℝ}
    (a : Captures s U r ε δ Q) (rank : finrank ℝ P ≤ r)
    (f : Fixed s U P.starProjection ε) (p : 0 ≤ δ) (T : E ⊗[ℝ] F) :
    ‖firstOp Qᗮ.starProjection (firstOp P.starProjection T)‖ ≤ δ*‖T‖ := by
  rw [← first_mul]
  apply (first_norm _ _).trans
  refine mul_le_mul_of_nonneg_right (opNorm_le_bound _ p fun x => ?_) (norm_nonneg _)
  exact (a.dual rank f (x := P.starProjection x) (P.orthogonalProjectionOnto x).prop p).trans
    (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le x) p)

end Sketch
end BGT.Gap.Power.Rotations
