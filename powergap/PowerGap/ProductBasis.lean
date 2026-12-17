/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NoSample

/-! A finite model of a real tensor power. Pure tensors have the product inner product and orthogonal changes of basis lift to rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)

def mono (z : I → E) : F := ∑ x, (∏ i, ⟪z i,b (x i)⟫) • c x

theorem mono_entry (z : I → E) (x : I → D) :
    ⟪mono b c z,c x⟫ = ∏ i, ⟪z i,b (x i)⟫ := by
  classical
  simp [mono,sum_inner,real_inner_smul_left,OrthonormalBasis.inner_eq_ite]

theorem mono_inner (z w : I → E) :
    ⟪mono b c z,mono b c w⟫ = ∏ i, ⟪z i,w i⟫ := by
  rw [← c.sum_inner_mul_inner]
  have m (x : I → D) : ⟪c x,mono b c w⟫ = ∏ i, ⟪b (x i),w i⟫ := by
    rw [real_inner_comm,mono_entry]
    exact prod_congr rfl fun i _ => real_inner_comm _ _
  simp only [mono_entry,m,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => ⟪z i,b a⟫*⟪b a,w i⟫)]
  simp only [b.sum_inner_mul_inner]

theorem mono_norm (z : I → E) :
    ‖mono b c z‖ = ∏ i, ‖z i‖ := by
  have e : ‖mono b c z‖^2 = (∏ i, ‖z i‖)^2 := by
    rw [← real_inner_self_eq_norm_sq,mono_inner]
    simp only [real_inner_self_eq_norm_sq,prod_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)).mp e

theorem mono_basis [DecidableEq D] (x : I → D) :
    mono b c (fun i => b (x i)) = c x := by
  unfold mono
  have h (y : I → D) :
      (∏ i, ⟪b (x i),b (y i)⟫) = diag x y := by
    simp only [OrthonormalBasis.inner_eq_ite]
    exact diag_prod x y
  simp [h,diag,ite_smul]

theorem mono_orthonormal [DecidableEq D] (V : Rot E) :
    Orthonormal ℝ (fun x : I → D => mono b c (fun i => V (b (x i)))) := by
  rw [orthonormal_iff_ite]
  intro x y
  rw [mono_inner]
  simp only [V.inner_map_map,OrthonormalBasis.inner_eq_ite]
  exact diag_prod x y

variable [FiniteDimensional ℝ F] [DecidableEq D]

def liftedBasis (V : Rot E) : OrthonormalBasis (I → D) ℝ F :=
  OrthonormalBasis.mk (mono_orthonormal b c V)
    ((mono_orthonormal b c V).linearIndependent.span_eq_top_of_card_eq_finrank'
      (Module.finrank_eq_card_basis c.toBasis).symm).ge

def liftRot (V : Rot E) : Rot F := c.equiv (liftedBasis b c V) (Equiv.refl _)

theorem lift_basis (V : Rot E) (x : I → D) :
    liftRot b c V (c x) = mono b c (fun i => V (b (x i))) := by
  rw [liftRot,OrthonormalBasis.equiv_apply_basis,liftedBasis,OrthonormalBasis.coe_mk]
  rfl

end Sketch
end BGT.Gap.Power.Rotations
