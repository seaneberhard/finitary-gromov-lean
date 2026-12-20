/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ExchangeUnion

/-! The block kernel of a product on disjoint sets is obtained by multiplying the coefficient matrices and summing redundant indices. -/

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

def combineSlots (t : Finset I) (K L : (I → D) → (I → D) → E →L[ℝ] E)
    (x z : I → D) := ∑ b, K (exchange t x b) (exchange t z b) *
      L (exchange t b x) (exchange t b z)

theorem slots_apply (s : Finset I) (K : (I → D) → (I → D) → E →L[ℝ] E)
    (f : Rows (I → D) E) (x : I → D) :
    onSlots s K f x = ∑ z, K (exchange s z x) z (f (exchange s x z)) := rfl

set_option maxHeartbeats 2400000 in
theorem slots_mul (h : Disjoint s t) :
    onSlots s K * onSlots t L = onSlots (s ∪ t) (combineSlots t K L) := by
  ext f x
  simp only [mul_apply_eq_comp,slots_apply,map_sum,combineSlots,sum_apply,exchange_outside h.symm]
  rw [exchange_sum t]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  obtain ⟨e,l,m⟩ := exchange_combined h x a b
  rw [e,l,m]

end Sketch
end BGT.Gap.Power.Rotations
