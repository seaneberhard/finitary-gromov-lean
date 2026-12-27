/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPacketCut

/-! Orthogonal compression of both slots as a single contraction on the tensor product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


def clip (Q : Submodule ℝ E) : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E) :=
  (show (E ⊗[ℝ] E) →ₗ[ℝ] (E ⊗[ℝ] E) from
    { toFun := fun x => vec (squash Q x)
      map_add' := fun _ _ => by rw [map_add,vec_add]
      map_smul' := fun _ _ => by rw [map_smul,vec_smul,RingHom.id_apply] }).toContinuousLinearMap

theorem clip_apply (Q : Submodule ℝ E) (x : E ⊗[ℝ] E) :
    clip Q x = vec (squash Q x) := rfl

theorem clip_norm (Q : Submodule ℝ E) : ‖clip Q‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,clip_apply]
  change ‖vec (Q.starProjection*mat x*Q.starProjection)‖ ≤ _
  exact (vec_right_contraction _ Q.starProjection_norm_le).trans
    ((left_hs Q _).trans_eq (by rw [vec_mat]))

theorem clip_adjoint (Q : Submodule ℝ E) : adjoint (clip Q) = clip Q := by
  apply isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪clip Q x,y⟫ = ⟪x,clip Q y⟫
  rw [clip_apply,clip_apply]
  conv => lhs; rhs; rw [← vec_mat y]
  conv => rhs; lhs; rw [← vec_mat x]
  rw [vec_trace,vec_trace]
  change realTr (adjoint (Q.starProjection*mat x*Q.starProjection)*mat y) =
    realTr (adjoint (mat x)*(Q.starProjection*mat y*Q.starProjection))
  rw [transpose_mul,transpose_mul,proj_adj,mul_assoc,realTr_comm Q.starProjection]
  simp only [mul_assoc]


end Front
end BGT.Gap.Power.Rotations
