/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FieldLine

/-! Remove the four scalar translates of the exceptional space. All remaining lines allow independent sign changes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K A : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E}

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem perp_symmetry (h : P ≤ Qᗮ) : Q ≤ Pᗮ := by
  intro v a
  exact (mem_orthogonal _ _).mpr fun w b => (mem_orthogonal' _ _).mp (h b) v a

def forbidden (J K : E →L[ℝ] E) (Q : Submodule ℝ E) : Submodule ℝ E :=
  (Q ⊔ Q.map J.toLinearMap) ⊔ (Q.map K.toLinearMap ⊔ Q.map (J*K).toLinearMap)

theorem forbidden_rank (J K : E →L[ℝ] E) (Q : Submodule ℝ E) :
    finrank ℝ (forbidden J K Q) ≤ 4 * finrank ℝ Q := by
  refine (add_rank_bound _ _).trans ?_
  apply le_trans (Nat.add_le_add (add_rank_bound _ _) (add_rank_bound _ _))
  rw [show 4*finrank ℝ Q = (finrank ℝ Q + finrank ℝ Q) + (finrank ℝ Q + finrank ℝ Q) by omega]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (finrank_map_le _ _))
    (Nat.add_le_add (finrank_map_le _ _) (finrank_map_le _ _))

theorem field_free (s : ScalarList J K) (h : x ∈ (forbidden J K Q)ᗮ) :
    fieldLine J K x ≤ Qᗮ := by
  obtain ⟨j,k,a,_⟩ := field_skew s
  have b : Q ≤ forbidden J K Q := le_trans le_sup_left le_sup_left
  have m {D : E →L[ℝ] E} (g : adjoint D = -D)
      (q : Q.map D.toLinearMap ≤ forbidden J K Q) :
      D x ∈ Qᗮ := by
    apply (mem_orthogonal _ _).mpr
    intro z w
    rw [← adjoint_inner_left,g,neg_apply,inner_neg_left,
      (mem_orthogonal _ _).mp h (D z) (q ⟨z,w,rfl⟩),neg_zero]
  exact fieldLine_le.mpr ⟨orthogonal_le b h,m j (le_trans le_sup_right le_sup_left),
    m k (le_trans le_sup_left le_sup_right),m a (le_trans le_sup_right le_sup_right)⟩

theorem skew_preserves_orthogonal (a : adjoint A = -A)
    (h : ∀ z ∈ P, A z ∈ P) (v : x ∈ Pᗮ) : A x ∈ Pᗮ := by
  apply (mem_orthogonal _ _).mpr
  intro z w
  rw [← adjoint_inner_left,a,neg_apply,inner_neg_left,
    (mem_orthogonal _ _).mp v _ (h z w),neg_zero]

theorem field_orthogonal (s : ScalarList J K) (h : y ∈ (fieldLine J K x)ᗮ) :
    fieldLine J K y ≤ (fieldLine J K x)ᗮ := by
  obtain ⟨j,k,_⟩ := field_skew s
  obtain ⟨u,v⟩ := field_stable s x
  have a := skew_preserves_orthogonal k v h
  exact fieldLine_le.mpr ⟨h,skew_preserves_orthogonal j u h,a,skew_preserves_orthogonal j u a⟩

omit [FiniteDimensional ℝ E] in
theorem field_sub (h : fieldLine J K x ≤ P) (g : fieldLine J K y ≤ P) :
    fieldLine J K (x-y) ≤ P := by
  obtain ⟨a,b,c,d⟩ := fieldLine_le.mp h
  obtain ⟨e,f,i,j⟩ := fieldLine_le.mp g
  rw [fieldLine_le,map_sub,map_sub,map_sub]
  exact ⟨P.sub_mem a e,P.sub_mem b f,P.sub_mem c i,P.sub_mem d j⟩

end Sketch
end BGT.Gap.Power.Rotations
