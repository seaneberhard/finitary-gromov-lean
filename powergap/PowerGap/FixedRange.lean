/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AlmostFixedCount

/-! A right singular subspace controls all almost fixed vectors, without a normality assumption or a loss of a logarithmic factor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap Submodule
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {x y z w : F} {ε : ℝ}

theorem contraction_lower {Z : F →L[ℝ] F} (b : ‖Z‖ ≤ 1/2) (x : F) :
    ‖x‖ ≤ 2*‖(1-Z) x‖ := by
  have u := (Z.le_opNorm x).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  have v := norm_sub_norm_le x (Z x)
  change ‖x‖ ≤ 2*‖x-Z x‖
  linarith only [u,v]

variable [FiniteDimensional ℝ F] {X : F →L[ℝ] F} {P : Submodule ℝ F}

theorem contraction_equiv {Z : F →L[ℝ] F} (b : ‖Z‖ ≤ 1/2) :
    ∃ g : F ≃ₗ[ℝ] F, ∀ x, g x = (1-Z) x := by
  let f := (1-Z).toLinearMap
  have inj : Function.Injective f := by
    intro u v e
    have eq : (1-Z) (u-v) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr e
    have low := contraction_lower b (u-v)
    rw [eq,norm_zero,mul_zero] at low
    exact sub_eq_zero.mp (norm_le_zero_iff.mp low)
  exact ⟨LinearEquiv.ofBijective f ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,fun _ => rfl⟩

theorem fixed_space (cut : ‖X*Pᗮ.starProjection‖ ≤ 1/2) :
    ∃ Q : Submodule ℝ F, finrank ℝ Q ≤ finrank ℝ P ∧
      ∀ z : F, ∃ y ∈ Q, ‖z-y‖ ≤ 2*‖X z-z‖ := by
  obtain ⟨g,eq⟩ := contraction_equiv cut
  let h := g.symm.toLinearMap.comp X.toLinearMap
  refine ⟨P.map h,finrank_map_le _ _,?_⟩
  intro z
  refine ⟨h (P.starProjection z),⟨P.starProjection z,(P.orthogonalProjectionOnto z).property,rfl⟩,?_⟩
  apply (contraction_lower cut _).trans
  rw [← eq,map_sub,show g (h (P.starProjection z)) = X (P.starProjection z) from
    g.apply_symm_apply _,eq]
  change 2*‖z - X (Pᗮ.starProjection z) - X (P.starProjection z)‖ ≤ _
  rw [← sub_add_eq_sub_sub,add_comm (X _) (X _),← map_add,starProjection_add_starProjection_orthogonal,norm_sub_rev]

end Sketch
end BGT.Gap.Power.Rotations
