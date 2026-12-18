/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CrossExpansion

/-! For two cuts the off-diagonal term is bounded by the square root of the purity on the intersection times the two energies. -/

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

theorem cross_all (hs : Cooperates s (west e)) (ht : Cooperates t (east e))
    (v : (I → D) → E) (f : Rows (I → D) E) :
    ⟪block v s f,block v t f⟫ =
      ∑ c, ∑ a, ∑ b, ∑ z, ∑ w, mixGram e v a z b w *
        (reduceRow (west e) v f (b,c) z * reduceRow (east e) v f (a,c) w) := by
  rw [PiLp.inner_apply,← e.symm.sum_comp,Fintype.sum_prod_type,sum_comm,Fintype.sum_prod_type]
  conv_lhs => arg 2; ext; rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => cross_one hs ht v f a b c

theorem crossed_blocks (p : 0 ≤ θ)
    (cap : ⟪block v (s ∩ t) (WithLp.toLp 2 v),WithLp.toLp 2 v⟫ ≤ θ^2)
    (f : Rows (I → D) E) :
    2*⟪block v s f,block v t f⟫ ≤ θ*(⟪block v s f,f⟫+⟪block v t f,f⟫) := by
  let e := fourParts s t D
  have hs := cooperates_west (D := D) s t
  have ht := cooperates_east (D := D) s t
  have h := (mixGram_sq (cooperates_common (D := D) s t) v).le.trans cap
  rw [cross_all hs ht,reduced_energy hs,reduced_energy ht]
  conv_rhs =>
    arg 2
    arg 1
    rw [Fintype.sum_prod_type,sum_comm]
  conv_rhs =>
    arg 2
    arg 2
    rw [Fintype.sum_prod_type,sum_comm]
  rw [← sum_add_distrib,mul_sum,mul_sum]
  exact sum_le_sum fun c _ => crossing (fun b => reduceRow (west e) v f (b,c))
    (fun a => reduceRow (east e) v f (a,c)) (mixGram e v) p h

end Sketch
end BGT.Gap.Power.Rotations
