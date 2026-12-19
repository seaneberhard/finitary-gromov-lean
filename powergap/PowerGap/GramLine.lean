/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FieldOrthogonal
public import PowerGap.SlotInsert

/-! The scalar pair matrices preserve the common exceptional space and its orthogonal complement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I} {T : E ⊗[ℝ] Tail i D}

theorem full_line (s : ScalarList J K) {x : E} (h : x ∈ (forbidden J K Q)ᗮ) :
    fieldLine J K x ≤ (forbidden J K Q)ᗮ := by
  have hQ : Q ≤ (fieldLine J K x)ᗮ := perp_symmetry (field_free s h)
  have l (z : E) (w : z ∈ Q) := fieldLine_le.mp (field_orthogonal s (hQ w))
  apply perp_symmetry
  refine sup_le (sup_le hQ ?_) (sup_le ?_ ?_)
  · rintro _ ⟨z,w,rfl⟩; exact (l z w).2.1
  · rintro _ ⟨z,w,rfl⟩; exact (l z w).2.2.1
  rintro _ ⟨z,w,rfl⟩; exact (l z w).2.2.2

theorem scalar_preserves (s : ScalarList J K) {x : E} (h : x ∈ forbidden J K Q) :
    fieldLine J K x ≤ forbidden J K Q := by
  obtain ⟨j,k,a,_⟩ := field_skew s
  have l (z : E) (w : z ∈ (forbidden J K Q)ᗮ) := fieldLine_le.mp (full_line s w)
  apply fieldLine_le.mpr
  rw [← orthogonal_orthogonal (forbidden J K Q)] at h
  have v := skew_preserves_orthogonal j (fun z w => (l z w).2.1) h
  have u := skew_preserves_orthogonal k (fun z w => (l z w).2.2.1) h
  have p := skew_preserves_orthogonal a (fun z w => (l z w).2.2.2) h
  rw [orthogonal_orthogonal] at h v u p
  exact ⟨h,v,u,p⟩

theorem unit_line (J K : E →L[ℝ] E) (v : UnitIndex J K) (x : E) :
    mat (unitTensor J K v) x ∈ fieldLine J K x := by
  have m : unitTensor J K v ∈ pairSpace J K :=
    (stdOrthonormalBasis ℝ (pairSpace J K) v).prop
  obtain ⟨⟨a,b,c,d⟩,e⟩ := m
  rw [← e]
  change mat (vec _) x ∈ _
  rw [mat_vec]
  obtain ⟨w,u,g,k⟩ := (fieldLine_le (x := x) (J := J) (K := K)).mp le_rfl
  simp only [add_apply,smul_apply]
  exact add_mem (add_mem (add_mem (smul_mem _ _ w) (smul_mem _ _ u)) (smul_mem _ _ g))
    (smul_mem _ _ k)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
