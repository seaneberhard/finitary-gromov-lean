/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramCode
public import Mathlib.Algebra.Algebra.Operations

/-! Dimension accounting for products of spaces of scalar functions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Finset I}

variable {V W : Submodule ℝ (I → ℝ)} {m n : ℕ}

def HasList (V : Submodule ℝ (I → ℝ)) (m : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (u : A → I → ℝ),
    V = Submodule.span ℝ (Set.range u) ∧ Fintype.card A ≤ m

theorem HasList.bound (l : HasList V n) : finrank ℝ V ≤ n := by
  obtain ⟨A,_,u,rfl,h⟩ := l
  exact (finrank_range_le_card u).trans h

theorem HasList.mul (v : HasList V m) (w : HasList W n) :
    HasList (V*W) (m*n) := by
  obtain ⟨A,_,u,rfl,h⟩ := v
  obtain ⟨B,_,t,rfl,k⟩ := w
  refine ⟨A × B, inferInstance, fun x => u x.1 * t x.2, ?_, by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul h k⟩
  rw [Submodule.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩

theorem HasList.pow (v : HasList V m) (k : ℕ) :
    HasList (V^k) (m^k) := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,?_,by simp⟩
    rw [pow_zero,Submodule.one_eq_span]
    simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul v

theorem list_of_finrank [Fintype I] (V : Submodule ℝ (I → ℝ)) :
    HasList V (finrank ℝ V) := by
  let b := finBasis ℝ V
  refine ⟨Fin (finrank ℝ V),inferInstance,fun i => (b i).val,?_,by simp⟩
  have q := congrArg (Submodule.map V.subtype) b.span_eq
  rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,
    ← Set.range_comp] at q
  exact q.symm

end Sketch
end BGT.Gap.Power.Rotations
