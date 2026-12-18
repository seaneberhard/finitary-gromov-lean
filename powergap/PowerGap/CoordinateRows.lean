/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CosineOperator
public import PowerGap.CodeTrace

/-! All first degree matrix coefficients in a relative rotation use a common space of dimension at most d squared plus one. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {I : Type}

omit [FiniteDimensional ℝ E] in
theorem coordinate_space (f : I → Rot E) (c : OrthonormalBasis A ℝ E) :
    ∃ W : Submodule ℝ (I → ℝ), HasList W ((Fintype.card A)^2 + 1) ∧
    1 ∈ W ∧ ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W := by
  let g : Option (A × A) → I → ℝ := fun a =>
    a.elim 1 fun v i => ⟪op (f i) (c v.1),c v.2⟫
  let W := Submodule.span ℝ (Set.range g)
  refine ⟨W,⟨_,inferInstance,g,rfl,by simp [sq]⟩,Submodule.subset_span ⟨none,rfl⟩,?_⟩
  intro x y
  have col (j : A) : (fun i => ⟪op (f i) (c j),y⟫) ∈ W := by
    have h : (fun i => ⟪op (f i) (c j),y⟫) =
        ∑ k, ⟪c k,y⟫ • g (some (j,k)) := by
      ext i
      rw [Finset.sum_apply,← c.sum_inner_mul_inner]
      apply sum_congr rfl
      intro k _
      exact mul_comm _ _
    rw [h]
    exact W.sum_mem fun k _ => W.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩)
  have h : (fun i => ⟪op (f i) x,y⟫) =
      ∑ j, ⟪c j,x⟫ • (fun i => ⟪op (f i) (c j),y⟫) := by
    ext i
    rw [Finset.sum_apply]
    conv_lhs => rw [← c.sum_repr' x]
    rw [map_sum,sum_inner]
    simp only [map_smul,real_inner_smul_left,Pi.smul_apply,smul_eq_mul]
  rw [h]
  exact W.sum_mem fun j _ => W.smul_mem _ (col j)

theorem cosine_lift {W : Submodule ℝ (I → ℝ)} (f : I → Rot E)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (g : Rot E) (b : I → OrthonormalBasis A ℝ E) (z : I → A → ℝ)
    (d : ∀ i, Diagonal (b i) (cosOp (g⁻¹ * f i)) (z i)) :
    z ∈ liftRows b W := by
  intro x y
  have e (i : I) : specOp (b i) (z i) = cosOp (g⁻¹ * f i) :=
    specOp_ext (d i).eval
  have r (i : I) (x y : E) : ⟪op (g⁻¹ * f i) x,y⟫ = ⟪op (f i) x,op g y⟫ := by
    rw [map_mul,← adjoint_inner_left,counit]
    rfl
  have a (i : I) : ⟪op (g⁻¹ * f i)⁻¹ x,y⟫ = ⟪op (g⁻¹ * f i) y,x⟫ := by
    rw [real_inner_comm x,← adjoint_inner_left,counit]
    rfl
  simp_rw [e,cosOp,smul_apply,real_inner_smul_left,add_apply,inner_add_left,a,r]
  exact W.smul_mem _ (W.add_mem (rows x (op g y)) (rows y (op g x)))

end Sketch
end BGT.Gap.Power.Rotations
