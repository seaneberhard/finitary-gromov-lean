/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpanPrice
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! A determinant of size k multiplies the degree budget by k. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I A R : Type} [CommRing R] [Algebra ℝ R]
  {W : Submodule ℝ R}

theorem row_prod {s : Finset A} {f : A → R} (h : ∀ i ∈ s, f i ∈ W) :
    ∏ i ∈ s, f i ∈ W ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,card_empty,pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert a s ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,pow_succ']
    exact Submodule.mul_mem_mul (h _ (mem_insert_self _ _))
      (ih (fun i hi => h _ (mem_insert_of_mem hi)))

variable [Fintype A]

theorem row_det [DecidableEq A] (M : Matrix A A R) (h : ∀ i j, M i j ∈ W) :
    M.det ∈ W ^ Fintype.card A := by
  rw [Matrix.det_apply]
  apply Submodule.sum_mem
  intro σ _
  have u : ∏ i, M (σ i) i ∈ W ^ Fintype.card A := by
    rw [← card_univ]
    exact row_prod fun i _ => h _ _
  exact (W^Fintype.card A).toAddSubgroup.zsmul_mem u (Equiv.Perm.sign σ : ℤ)

omit [Algebra ℝ R] in
theorem eval_det [DecidableEq A] (M : Matrix A A (I → R)) (i : I) :
    M.det i = (Matrix.of fun j k => M j k i).det := by
  exact (RingHom.map_det (Pi.evalRingHom _ i) M)

end Sketch
end BGT.Gap.Power.Rotations
