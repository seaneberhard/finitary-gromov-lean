/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandActions
public import PowerGap.LocalMetric

/-! All the restriction maps are nonexpansive, and agreement there bounds every column in the selected subspace. -/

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
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

theorem acts_of_projection (h : op U*P.starProjection = P.starProjection*op U) :
    actsInside P U := by
  have z : commError P.starProjection U ≤ 0 := by
    rw [commError,h,sub_self,norm_zero]
  obtain ⟨V,v⟩ := plane_polar z (by norm_num)
  rw [mul_zero] at v
  exact ⟨V,v⟩

variable {I : Type} {R : I → Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
theorem action_metric (i : I) (X : Rot E) (x : X ∈ subspaceGroup R)
    (Y : Rot E) (y : Y ∈ subspaceGroup R) :
    ud (actionAt (R i) X) (actionAt (R i) Y) ≤ ud X Y := by
  have a : actsInside (R i) X := x i
  have b : actsInside (R i) Y := y i
  have t := a.witness.pullback b.witness le_rfl (ud.nonneg X Y) le_rfl
  rw [mul_zero,zero_add] at t
  exact t

omit [FiniteDimensional ℝ E] in
theorem action_column (f : U ∈ subspaceGroup R) (h : V ∈ subspaceGroup R)
    {i : I} (b : ud (actionAt (R i) U) (actionAt (R i) V) ≤ ε) (u : x ∈ R i) :
    ‖U x-V x‖ ≤ ε*‖x‖ := by
  have k : actsInside (R i) U := f i
  have j : actsInside (R i) V := h i
  let z : R i := ⟨x,u⟩
  have t := ((op (actionAt (R i) U)-op (actionAt (R i) V)).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  rwa [sub_apply,op_apply,op_apply,← norm_coe,Submodule.coe_sub,← k.eq,← j.eq] at t

end Sketch
end BGT.Gap.Power.Rotations
