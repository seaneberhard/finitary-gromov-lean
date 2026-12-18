/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotExchange

/-! Apply a marginal, or its partial transpose in the first factor, leaving all the other coordinates unchanged. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

def onSlots (s : Finset I) (K : (I → D) → (I → D) → E →L[ℝ] E) :
    Rows (I → D) E →L[ℝ] Rows (I → D) E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f => WithLp.toLp 2 fun x => ∑ z, K (exchange s z x) z (f (exchange s x z))
    map_add' := by
      intro f g
      ext x
      change ∑ z, K (exchange s z x) z (f (exchange s x z) + g (exchange s x z)) = _
      simp only [map_add,sum_add_distrib]
      rfl
    map_smul' := by
      intro a f
      ext x
      change ∑ z, K (exchange s z x) z (a • f (exchange s x z)) = _
      simp only [map_smul,← Finset.smul_sum]
      rfl
  }

def block (v : (I → D) → E) (s : Finset I) :=
  onSlots s (fun x z => rankOne ℝ (v x) (v z))

def flippedBlock (v : (I → D) → E) (s : Finset I) :=
  onSlots s (fun x z => rankOne ℝ (v z) (v x))

theorem block_apply (v : (I → D) → E) (s : Finset I) (f : Rows (I → D) E) (x : I → D) :
    block v s f x = ∑ z, ⟪v z,f (exchange s x z)⟫ • v (exchange s z x) := rfl

theorem flippedBlock_apply (v : (I → D) → E) (s : Finset I) (f : Rows (I → D) E) (x : I → D) :
    flippedBlock v s f x = ∑ z, ⟪v (exchange s z x),f (exchange s x z)⟫ • v z := rfl

theorem block_row (h : Cooperates s e) (v : (I → D) → E) (f : Rows (I → D) E) (a : U) (y : V) :
    block v s f (e.symm (a,y)) =
      ∑ b, ∑ z, ⟪v (e.symm (b,z)),f (e.symm (b,y))⟫ • v (e.symm (a,z)) := by
  rw [block_apply,← e.symm.sum_comp,Fintype.sum_prod_type]
  simp only [h.apply]

theorem flipped_row (h : Cooperates s e) (v : (I → D) → E) (f : Rows (I → D) E) (a : U) (y : V) :
    flippedBlock v s f (e.symm (a,y)) =
      ∑ b, ∑ z, ⟪v (e.symm (a,z)),f (e.symm (b,y))⟫ • v (e.symm (b,z)) := by
  rw [flippedBlock_apply,← e.symm.sum_comp,Fintype.sum_prod_type]
  simp only [h.apply]

end Sketch
end BGT.Gap.Power.Rotations
