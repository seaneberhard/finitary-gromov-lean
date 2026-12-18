/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotComposition

/-! The partial transpose reverses a product whose factors act in disjoint sets of the other positions. -/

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

variable {K L : (I → D) → (I → D) → E →L[ℝ] E}
  {A B A' B' : Rows (I → D) E →L[ℝ] Rows (I → D) E}

def slotDual (K : (I → D) → (I → D) → E →L[ℝ] E) (x z : I → D) := adjoint (K x z)

theorem dual_slots (s : Finset I) (K : (I → D) → (I → D) → E →L[ℝ] E) :
    Reverses (onSlots s K) (onSlots s (slotDual K)) := by
  intro f g u w
  simp only [PiLp.inner_apply,slots_apply,sum_inner,place_apply,slotDual,map_smul,
    real_inner_smul_left,real_inner_smul_right,adjoint_inner_left]
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  rw [real_inner_comm w]

set_option maxHeartbeats 650000 in
theorem dual_mul (h : Disjoint s t) :
    onSlots t (slotDual L) * onSlots s (slotDual K) =
      onSlots (s ∪ t) (slotDual (combineSlots t K L)) := by
  have adj (M N : E →L[ℝ] E) : adjoint (M*N) = adjoint N * adjoint M :=
    adjoint_comp M N
  ext f x
  simp only [mul_apply_eq_comp,slots_apply,map_sum,slotDual,combineSlots,sum_apply,
    exchange_outside h,adj]
  rw [sum_comm,exchange_sum t]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  obtain ⟨e,l,m⟩ := exchange_combined h x a b
  rw [e,l,← exchange_comm h,m]

end Sketch
end BGT.Gap.Power.Rotations
