/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CrossGram

/-! Expand the inner product of the two marginals at fixed values of the three outside coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D U A B C E : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Finset I} {v : (I → D) → E} {θ δ : ℝ}

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {e : (I → D) ≃ U × A × B × C} {d : (I → D) ≃ X × Y}

theorem cross_one (hs : Cooperates s (west e)) (ht : Cooperates t (east e))
    (v : (I → D) → E) (f : Rows (I → D) E) (a : A) (b : B) (c : C) :
    ∑ u, ⟪block v s f (e.symm (u,a,b,c)),block v t f (e.symm (u,a,b,c))⟫ =
      ∑ z, ∑ w, mixGram e v a z b w *
        (reduceRow (west e) v f (b,c) z * reduceRow (east e) v f (a,c) w) := by
  have westrow (u : U) : block v s f (e.symm (u,a,b,c)) =
      ∑ z, reduceRow (west e) v f (b,c) z • v (e.symm (u,a,z)) :=
    reduced_row hs v f (u,a) (b,c)
  have eastrow (u : U) : block v t f (e.symm (u,a,b,c)) =
      ∑ w, reduceRow (east e) v f (a,c) w • v (e.symm (u,w.1,b,w.2)) :=
    reduced_row ht v f (u,b) (a,c)
  simp only [westrow,eastrow,sum_inner,real_inner_smul_left]
  simp only [inner_sum,real_inner_smul_right,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [mixGram,sum_mul]
  exact sum_congr rfl fun u _ => by ring

end Sketch
end BGT.Gap.Power.Rotations
