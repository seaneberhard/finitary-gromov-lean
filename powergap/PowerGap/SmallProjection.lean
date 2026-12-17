/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SkewSum

/-! The exceptional space expanded by the scalar list costs at most four times its rank. Its projection has the corresponding small normalized trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

theorem proj_expand (W : Submodule ℝ E) (c : OrthonormalBasis I ℝ W) :
    W.starProjection = ∑ i, rankOne ℝ (c i : E) (c i : E) := by
  ext x
  have h (i : I) : ⟪(c i:E),x⟫ = ⟪c i,W.orthogonalProjectionOnto x⟫ := by
    have e := W.inner_starProjection_left_eq_right (c i : E) x
    rw [starProjection_eq_self_iff.mpr (c i).property] at e
    exact e
  simp only [sum_apply,rankOne_apply,h]
  have v := congrArg (W.subtype : W →ₗ[ℝ] E) (expand_basis c (W.orthogonalProjectionOnto x))
  rw [map_sum] at v
  simp only [map_smul] at v
  exact v.symm

theorem proj_thin (W : Submodule ℝ E) :
    Thin W.starProjection (dR W * (dR E)⁻¹) := by
  let c := stdOrthonormalBasis ℝ W
  rw [proj_expand W c]
  have h (i) : ‖(c i:E)‖ ≤ 1 := (c.orthonormal.1 i).le
  simpa only [card_univ,Fintype.card_fin,dR] using
    (Thin.sum univ (fun i => rankOne ℝ (c i:E) (c i:E)) (fun i _ => rank_thin (h i) (h i)))

theorem proj_small (W : Submodule ℝ E) : ‖W.starProjection‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact W.norm_starProjection_apply_le _

omit [Fintype I] in
theorem rank_sup_bound (s : Finset I) (U : I → Submodule ℝ E)
    (d : ℕ) (h : ∀ i, finrank ℝ (U i) ≤ d) :
    finrank ℝ ↥(s.sup U) ≤ s.card*d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s a ih =>
    rw [Finset.sup_insert,card_insert_of_notMem a,add_mul,one_mul]
    have m := finrank_sup_add_finrank_inf_eq (U i) (s.sup U)
    have := h i
    omega

def exceptionalHull (Q : Submodule ℝ E) (R : Fin 4 → E →L[ℝ] E) :=
  univ.sup fun i => Q.map (R i).toLinearMap

theorem hull_rank (Q : Submodule ℝ E) (R : Fin 4 → E →L[ℝ] E) :
    finrank ℝ ↥(exceptionalHull Q R) ≤ 4 * finrank ℝ Q := by
  have h := rank_sup_bound (univ : Finset (Fin 4))
    (fun i => Q.map (R i).toLinearMap) (finrank ℝ Q) (fun i => finrank_map_le _ _)
  rw [card_univ,Fintype.card_fin] at h
  exact h

theorem hull_kill (R : Fin 4 → E →L[ℝ] E) {x : E} (h : x ∈ Q) (i : Fin 4) :
    (exceptionalHull Q R)ᗮ.starProjection (R i x) = 0 := by
  rw [starProjection_apply_eq_zero_iff,orthogonal_orthogonal]
  have m : Q.map (R i).toLinearMap ≤ exceptionalHull Q R :=
    Finset.le_sup (f := fun i => Q.map (R i).toLinearMap) (mem_univ i)
  exact m (show R i x ∈ Q.map (R i).toLinearMap from ⟨x,h,rfl⟩)

theorem Thin.adj (h : Thin H ε) : Thin (adjoint H) ε := by
  intro D d
  rw [← tau_adj,transpose_mul,adjoint_adjoint,tau_comm]
  exact h _ ((adjoint.norm_map D).le.trans d)

structure Shield (Q : Submodule ℝ E) (R : Fin 4 → E →L[ℝ] E) (P : E →L[ℝ] E) (ε : ℝ) : Prop where
  bound : ‖P‖ ≤ 1
  zero : ∀ x ∈ Q, ∀ i, P (R i x) = 0
  trace : Thin (1-P) ε

theorem shield (Q : Submodule ℝ E) (R : Fin 4 → E →L[ℝ] E) :
    ∃ P, Shield Q R P (4*dR Q*(dR E)⁻¹) := by
  let W := exceptionalHull Q R
  refine ⟨Wᗮ.starProjection,proj_small _,fun _ h => hull_kill R h,?_⟩
  rw [show Wᗮ.starProjection = 1 - W.starProjection from W.starProjection_orthogonal,
    sub_sub_cancel]
  have h : dR W ≤ 4*dR Q := by unfold dR; exact_mod_cast hull_rank Q R
  intro D d
  exact (proj_thin W D d).trans
    (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (dR_nonneg E)))

end Sketch
end BGT.Gap.Power.Rotations
