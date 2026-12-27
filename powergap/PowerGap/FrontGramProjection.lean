/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGramRemainder

/-! An almost invariant low-rank image inside the exact support. -/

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


open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}


theorem gram_projection (a : RankError W r δ) (norm : ‖W‖ ≤ 7)
    (support : ∀ x, W x ∈ Pᗮ) (move : Fixed D id W η) (pos : 0 < g)
    (ep : 0 ≤ ε) (tiny : δ^2+(finrank ℝ E:ℝ)*g ≤ ε^2) :
    ∃ Q : Submodule ℝ E, Q ≤ Pᗮ ∧ finrank ℝ Q ≤ r ∧
      Fixed D id Q.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*(14*η))) ∧
      ‖Qᗮ.starProjection * W‖ ≤ ε := by
  obtain ⟨S,s,u⟩ := gram_low a
  have sym : (W*adjoint W).toLinearMap.IsSymmetric := by
    intro x y
    change ⟪W (adjoint W x),y⟫ = ⟪x,W (adjoint W y)⟫
    rw [← W.adjoint_inner_right,← W.adjoint_inner_left]
  have mov : Fixed D id (W*adjoint W) (14*η) := by
    intro X hx
    exact (commError_mul (move _ hx) ((commError_adjoint W _).le.trans (move _ hx))
      norm ((adjoint.norm_map _).le.trans norm)).trans_eq (by ring)
  obtain ⟨T,v,h,l,f⟩ := support_cut u sym (fun x => support (adjoint W x))
    mov pos (sq_nonneg _)
  exact ⟨T,v,h.trans s,f,gram_residual ep tiny l⟩

theorem rank_left (a : RankError W r δ) (small : ‖Z‖ ≤ 1) :
    RankError (Z*W) r δ := by
  obtain ⟨Q,V,rk,h,n⟩ := a
  refine ⟨Q.map Z.toLinearMap,Z*V,(finrank_map_le _ _).trans rk,
    fun x => ⟨V x,h x,rfl⟩,?_⟩
  rw [← mul_sub]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) small).trans n)


end Front
end BGT.Gap.Power.Rotations
