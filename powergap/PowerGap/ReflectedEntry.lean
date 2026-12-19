/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairGuard
public import PowerGap.ChangingBrackets

/-! The difference of two conjugates isolates the part of a column outside one field line. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {P Q L : Submodule ℝ E} {y w : E}

def reflectGap (L : Submodule ℝ E) (M : E →L[ℝ] E) := M - back (negateOn L) M

theorem back_at (V : Rot E) (M : E →L[ℝ] E) (x : E) :
    back V M x = V⁻¹ (M (V x)) := by
  rw [back,reverse_adj]
  rfl

theorem adj_back (V : Rot E) (M : E →L[ℝ] E) :
    adjoint (back V M) = back V (adjoint M) := by
  rw [back,transpose_mul,transpose_mul,adjoint_adjoint,back,mul_assoc]

theorem adj_reflect (L : Submodule ℝ E) (M : E →L[ℝ] E) :
    adjoint (reflectGap L M) = reflectGap L (adjoint M) := by
  rw [reflectGap,map_sub,adj_back]
  rfl

theorem reflect_at (v : x ∈ L) (M : E →L[ℝ] E) :
    reflectGap L M x = (2:ℝ) • Lᗮ.starProjection (M x) := by
  rw [reflectGap,sub_apply,back_at,negateOn_inv,negateOn_flip v,
    map_neg,map_neg,sub_neg_eq_add,negateOn,reflection_apply,two_smul,two_smul]
  abel

theorem reflect_zero (v : y ∈ Lᗮ) (h : M y ∈ Lᗮ) : reflectGap L M y = 0 := by
  rw [reflectGap,sub_apply,back_at,negateOn_inv,negateOn_fix v,negateOn_fix h,sub_self]

theorem guard_orthogonal (a : x ∈ L) (b : P ≤ (lineGuard Q L M)ᗮ) :
    P ≤ Qᗮ ∧ P ≤ Lᗮ ∧ M x ∈ Pᗮ ∧ adjoint M x ∈ Pᗮ ∧
    ∀ y ∈ P, M y ∈ Lᗮ := by
  have c := perp_symmetry b
  have j : L.map M.toLinearMap ≤ Pᗮ := (le_trans le_sup_left le_sup_right).trans c
  have k : L.map (adjoint M).toLinearMap ≤ Pᗮ := (le_trans le_sup_right le_sup_right).trans c
  refine ⟨b.trans (orthogonal_le (le_trans le_sup_left le_sup_left)),
    b.trans (orthogonal_le (le_trans le_sup_right le_sup_left)),
    j ⟨x,a,rfl⟩,k ⟨x,a,rfl⟩,?_⟩
  intro y hy
  apply (mem_orthogonal _ _).mpr
  intro z hz
  rw [← adjoint_inner_left]
  exact (mem_orthogonal' _ _).mp (k ⟨z,hz,rfl⟩) y hy

theorem projected_guard (a : P ≤ Lᗮ) (b : z ∈ Pᗮ) :
    Lᗮ.starProjection z ∈ Pᗮ := by
  rw [starProjection_orthogonal_val]
  exact sub_mem b (perp_symmetry a (L.starProjection_apply_mem _))

def lineSwap (J K : E →L[ℝ] E) (y x : E) := negateOn (fieldLine J K (y-x))

theorem swap_reflect (s : ScalarList J K) (e : ‖y‖ = ‖x‖)
    (p : fieldLine J K y ≤ (fieldLine J K x)ᗮ)
    (b : M x ∈ (fieldLine J K y)ᗮ) :
    back (lineSwap J K y x) (reflectGap (fieldLine J K x) M) y =
      (2:ℝ) • (fieldLine J K x)ᗮ.starProjection (M x) := by
  have c := projected_guard p b
  have d := (fieldLine J K x)ᗮ.starProjection_apply_mem (M x)
  have f := perp_symmetry (field_sub (perp_symmetry (field_orthogonal s c))
    (perp_symmetry (field_orthogonal s d)))
  rw [lineSwap,back_at,negateOn_inv,field_swap s e p,
    reflect_at (fieldLine_self _ _ _),map_smul,negateOn_fix (f (fieldLine_self _ _ _))]

end Sketch
end BGT.Gap.Power.Rotations
