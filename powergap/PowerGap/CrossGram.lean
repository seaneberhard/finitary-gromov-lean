/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ContractEnergy

/-! The cost of the mixed contraction equals the purity on the common slots. -/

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

def mixGram (e : (I → D) ≃ U × A × B × C) (v : (I → D) → E)
    (a : A) (z : B × C) (b : B) (w : A × C) :=
  ∑ u, ⟪v (e.symm (u,a,z)),v (e.symm (u,w.1,b,w.2))⟫

theorem mixGram_sq (h : Cooperates (s ∩ t) e) (v : (I → D) → E) :
    ∑ a, ∑ z, ∑ b, ∑ w, mixGram e v a z b w ^ 2 =
      ⟪block v (s ∩ t) (WithLp.toLp 2 v),WithLp.toLp 2 v⟫ := by
  rw [overlap_mass h]
  simp only [Fintype.sum_prod_type,mixGram]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [sum_comm]

end Sketch
end BGT.Gap.Power.Rotations
