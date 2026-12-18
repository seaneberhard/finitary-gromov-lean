/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotAdjoints
public import PowerGap.BlockProducts

/-! A bound for the partial transpose is preserved when disjoint marginals are added at the left of a product. -/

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

def SuffixBound (s : Finset I) (B : Rows (I → D) E →L[ℝ] Rows (I → D) E) (d : ℝ) :=
  ∀ (r : Finset I) (K : (I → D) → (I → D) → E →L[ℝ] E), Disjoint r s →
    ‖onSlots r K * B‖ ≤ ‖onSlots r (slotDual K)‖*d

theorem SuffixBound.one :
    SuffixBound (∅ : Finset I) (1 : Rows (I → D) E →L[ℝ] Rows (I → D) E) (finrank ℝ E) := by
  intro r K _
  rw [mul_one,mul_comm]
  have h := (dual_slots r K).bound (stdOrthonormalBasis ℝ E)
  simpa using h

theorem dual_marginal (v : (I → D) → E) (t : Finset I) :
    onSlots t (slotDual (fun x z => rankOne ℝ (v x) (v z))) = flippedBlock v t := by
  exact congrArg (onSlots t) (funext fun x => funext fun z => adjoint_rankOne (v x) (v z))

theorem SuffixBound.step (b : SuffixBound s B δ) (dp : 0 ≤ δ) (v : (I → D) → E)
    (a : Disjoint t s) (h : Disjoint r s) (f : Disjoint r t)
    (K : (I → D) → (I → D) → E →L[ℝ] E) :
    ‖onSlots r K * (block v t * B)‖ ≤ ‖onSlots r (slotDual K)‖*(‖mat (raw v)‖*δ) := by
  rw [← mul_assoc,block,slots_mul f]
  refine (b _ _ (disjoint_union_left.mpr ⟨h,a⟩)).trans ?_
  rw [← dual_mul f,dual_marginal,← mul_assoc,mul_comm ‖onSlots r (slotDual K)‖]
  exact mul_le_mul_of_nonneg_right ((norm_mul_le (flippedBlock v t) (onSlots r (slotDual K))).trans
    (mul_le_mul_of_nonneg_right (flipped_cap v t) (norm_nonneg (onSlots r (slotDual K))))) dp

end Sketch
end BGT.Gap.Power.Rotations
