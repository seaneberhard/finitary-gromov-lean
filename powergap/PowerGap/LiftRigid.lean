/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Embedding
public import PowerGap.WeightedWords

/-! Extend a projection by zero before testing for a split. The two sides of the commutator lose the intertwining error once each. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E F I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : E →ₗᵢ[ℝ] F}
  {U : Rot E} {W : Rot F} {δ τ σ : ℝ}

def Shadows (L : E →ₗᵢ[ℝ] F) (W : Rot F) (U : Rot E) (δ : ℝ) : Prop :=
  ∀ v, ‖W (L v) - L (U v)‖ ≤ δ * ‖v‖

theorem Shadows.symm (h : Shadows L W U δ) : Shadows L W.symm U.symm δ := by
  intro v
  rw [← W.norm_map,map_sub,W.apply_symm_apply,norm_sub_rev]
  simpa only [U.apply_symm_apply,U.symm.norm_map] using h (U.symm v)

theorem Shadows.mul {W' : Rot F} {U' : Rot E} {ε : ℝ}
    (h : Shadows L W U δ) (k : Shadows L W' U' ε) :
    Shadows L (W*W') (U*U') (ε+δ) := by
  intro v
  change ‖W (W' (L v))-L (U (U' v))‖ ≤ _
  rw [← sub_add_sub_cancel _ (W (L (U' v))),add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← map_sub,W.norm_map]
    exact k v
  simpa only [U'.norm_map] using h (U' v)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem counit (U : Rot E) : adjoint (op U) = op U.symm := U.adjoint_eq_symm

theorem Shadows.project (h : Shadows L W U δ) (p : 0 ≤ δ) (v : F) :
    ‖down L (W v) - U (down L v)‖ ≤ δ*‖v‖ := by
  let A := (op W.symm).comp (inc L) - (inc L).comp (op U.symm)
  have b : ‖A‖ ≤ δ := opNorm_le_bound _ p h.symm
  have c := ((adjoint A).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((adjoint.norm_map A).le.trans b) (norm_nonneg _))
  unfold A at c
  rw [map_sub,adjoint_comp,adjoint_comp,counit,counit] at c
  exact c

theorem Shadows.commutator (h : Shadows L W U δ) (p : 0 ≤ δ)
    {D : E →L[ℝ] E} (norm : ‖D‖ ≤ 1) (m : ‖D * op U - op U * D‖ ≤ σ) :
    ‖liftOp L D * op W - op W * liftOp L D‖ ≤ σ + 2*δ := by
  have sp := (norm_nonneg _).trans m
  apply opNorm_le_bound _ (by positivity)
  intro v
  have step (x : E) : ‖D x‖ ≤ ‖x‖ :=
    (D.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) norm)
  have a := (D*op U-op U*D).le_opNorm (down L v)
  change ‖D (U (down L v)) - U (D (down L v))‖ ≤ _ at a
  change ‖L (D (down L (W v))) - W (L (D (down L v)))‖ ≤ _
  rw [← sub_add_sub_cancel _ (L (D (U (down L v)))),
    ← sub_add_sub_cancel (L (D (U (down L v)))) (L (U (D (down L v))))]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  rw [show (σ + 2*δ)*‖v‖ = δ*‖v‖+(σ*‖v‖+δ*‖v‖) by ring]
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · rw [← map_sub,L.norm_map,← map_sub]
    exact (step _).trans (h.project p v)
  · rw [← map_sub,L.norm_map]
    exact a.trans (mul_le_mul m (down_le L v) (norm_nonneg _) sp)
  · rw [norm_sub_rev]
    exact (h _).trans (mul_le_mul_of_nonneg_left ((step _).trans (down_le L v)) p)

theorem Rigid.transfer {r : ℕ} {s : Finset I} {A : I → Rot E} {B : I → Rot F}
    (h : Rigid s (fun i => op (B i)) r τ) (track : ∀ i ∈ s, Shadows L (B i) (A i) δ)
    (p : 0 ≤ δ) (fit : σ + 2*δ ≤ τ) :
    Rigid s (fun i => op (A i)) r σ := by
  intro P test
  have pass := h (P.map L.toLinearMap) (by
    intro i hi
    rw [← lift_projection]
    exact ((track _ hi).commutator p P.starProjection_norm_le (test _ hi)).trans fit)
  have a := P.finrank_add_finrank_orthogonal
  have b := (P.map L.toLinearMap).finrank_add_finrank_orthogonal
  have c := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) L.injective
  rw [map_rank] at b pass
  omega

end BGT.Gap.Power.Rotations
