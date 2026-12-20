/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FieldOrthogonal
public import PowerGap.AdResidual

/-! Reflections negating field lines are admissible. Reflecting in the line of a difference exchanges two orthogonal unit vectors. -/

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

def negateOn (P : Submodule ℝ E) : Rot E := Pᗮ.reflection

theorem negateOn_fix (v : x ∈ Pᗮ) : negateOn P x = x :=
  reflection_mem_subspace_eq_self v

theorem negateOn_flip (v : x ∈ P) : negateOn P x = -x :=
  reflection_mem_subspace_orthogonalComplement_eq_neg (by rwa [orthogonal_orthogonal])

theorem negateOn_inv (P : Submodule ℝ E) : (negateOn P)⁻¹ = negateOn P :=
  reflection_inv

theorem negateOn_skew (a : adjoint A = -A) (h : ∀ z ∈ P, A z ∈ P) :
    A * op (negateOn P) = op (negateOn P) * A := by
  ext z
  change A (negateOn P z) = negateOn P (A z)
  rw [← starProjection_add_starProjection_orthogonal (K := P) z]
  have u := P.starProjection_apply_mem z
  have v := Pᗮ.starProjection_apply_mem z
  rw [map_add,negateOn_flip u,negateOn_fix v,map_add,map_neg,map_add A,
    map_add,negateOn_flip (h _ u),negateOn_fix (skew_preserves_orthogonal a h v)]

theorem field_sign (s : ScalarList J K) (free : fieldLine J K x ≤ Qᗮ) :
    Admissible Q J K (negateOn (fieldLine J K x)) := by
  obtain ⟨a,b,_⟩ := field_skew s
  obtain ⟨u,v⟩ := field_stable s x
  exact ⟨negateOn_skew a u,negateOn_skew b v,fun _ h => negateOn_fix (perp_symmetry free h)⟩

theorem field_skew_entry_zero (a : adjoint A = -A) (x : E) : ⟪A x,x⟫ = 0 := by
  have h := A.adjoint_inner_left x x
  rw [a,neg_apply,inner_neg_left,real_inner_comm x (A x)] at h
  rw [real_inner_comm]
  linarith

theorem field_swap_perp (s : ScalarList J K) (e : ‖x‖ = ‖y‖)
    (h : fieldLine J K x ≤ (fieldLine J K y)ᗮ) :
    x+y ∈ (fieldLine J K (x-y))ᗮ := by
  apply perp_symmetry (Q := ℝ ∙ (x+y)) _ (mem_span_singleton_self _)
  rw [fieldLine_le]
  have b (u : E) : u ∈ (ℝ ∙ (x+y) : Submodule ℝ E)ᗮ ↔ ⟪u,x+y⟫ = 0 := by
    rw [mem_orthogonal_singleton_iff_inner_left]
  have m {D : E →L[ℝ] E} (a : adjoint D = -D) (v : D x ∈ fieldLine J K x)
      (w : D y ∈ fieldLine J K y) : D (x-y) ∈ (ℝ ∙ (x+y) : Submodule ℝ E)ᗮ := by
    rw [b,map_sub,inner_sub_left,inner_add_right,inner_add_right,
      field_skew_entry_zero a,field_skew_entry_zero a,
      (mem_orthogonal' _ _).mp (h v) _ (fieldLine_self _ _ _),
      (mem_orthogonal' _ _).mp (perp_symmetry h w) _ (fieldLine_self _ _ _)]
    ring
  obtain ⟨j,k,p,_⟩ := field_skew s
  obtain ⟨_,a,c,d⟩ := (fieldLine_le (J := J) (K := K) (x := x)).mp le_rfl
  obtain ⟨_,f,i,l⟩ := (fieldLine_le (J := J) (K := K) (x := y)).mp le_rfl
  refine ⟨?_,m j a f,m k c i,m p d l⟩
  rw [b,inner_sub_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm x y,e]
  ring

theorem field_swap (s : ScalarList J K) (e : ‖x‖ = ‖y‖)
    (h : fieldLine J K x ≤ (fieldLine J K y)ᗮ) :
    negateOn (fieldLine J K (x-y)) x = y := by
  have a := negateOn_fix (field_swap_perp s e h)
  have b := negateOn_flip (fieldLine_self J K (x-y))
  rw [map_add] at a
  rw [map_sub] at b
  generalize negateOn (fieldLine J K (x-y)) x = u at *
  generalize negateOn (fieldLine J K (x-y)) y = v at *
  have r : u + u = y + y := by
    calc
      _ = (u+v)+(u-v) := by abel
      _ = _ := by rw [a,b]; abel
  exact smul_right_injective E (two_ne_zero' ℝ) (show (2:ℝ) • u = 2 • y by rw [two_smul,two_smul,r])

end Sketch
end BGT.Gap.Power.Rotations
