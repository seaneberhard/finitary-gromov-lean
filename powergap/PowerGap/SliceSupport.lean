/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceProjection

/-! Forgetting one block costs at most two rectangles of dimensions corank by ambient dimension. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

def sideMap (R : Submodule ℝ E) :
    ((E →L[ℝ] R) × (R →L[ℝ] E)) →ₗ[ℝ] (E →L[ℝ] E) where
  toFun f := R.subtypeL.comp f.1 + f.2.comp R.orthogonalProjectionOnto
  map_add' f g := by ext x; simp [add_add_add_comm]
  map_smul' c f := by ext x; simp [smul_add]

theorem side_rank (R : Submodule ℝ E) :
    finrank ℝ (LinearMap.range (sideMap R)) ≤ 2*finrank ℝ R*finrank ℝ E := by
  refine (LinearMap.finrank_range_le (sideMap R)).trans_eq ?_
  rw [finrank_prod,
    ← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] R) ≃ₗ[ℝ] E →L[ℝ] R).finrank_eq,
    ← (LinearMap.toContinuousLinearMap : (R →ₗ[ℝ] E) ≃ₗ[ℝ] R →L[ℝ] E).finrank_eq,
    finrank_linearMap,finrank_linearMap]
  ring

theorem side_member (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    A-innerCorner P A ∈ LinearMap.range (sideMap Pᗮ) := by
  refine ⟨(Pᗮ.orthogonalProjectionOnto.comp A,(P.starProjection*A).comp Pᗮ.subtypeL),?_⟩
  ext x
  change Pᗮ.starProjection (A x)+P.starProjection (A (Pᗮ.starProjection x)) =
    A x-P.starProjection (A (P.starProjection x))
  rw [starProjection_orthogonal_val,starProjection_orthogonal_val,map_sub,map_sub]
  abel

variable {H : Submodule ℝ (E →L[ℝ] E)}

theorem side_restore (f : ∃ B ∈ H, ‖innerCorner P A - B‖ ≤ r) :
    ∃ B ∈ (H ⊔ LinearMap.range (sideMap Pᗮ) : Submodule ℝ (E →L[ℝ] E)), ‖A-B‖ ≤ r := by
  obtain ⟨B,b,p⟩ := f
  refine ⟨_,mem_sup.mpr ⟨_,b,_,side_member P A,rfl⟩,?_⟩
  rwa [show A-(B+(A-innerCorner P A)) = innerCorner P A-B by abel]

end Sketch
end BGT.Gap.Power.Rotations
