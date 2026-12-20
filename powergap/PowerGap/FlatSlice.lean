/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Purity

/-! Bundle all slots apart from a chosen pair into one coefficient space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap

variable {A B X E F : Type} [Fintype A] [Fintype B] [Fintype X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (e : X ≃ A × B) (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ F) (v : X → E)

def slice (e : X ≃ A × B) (b : OrthonormalBasis A ℝ E)
    (c : OrthonormalBasis B ℝ F) (v : X → E) := pack c (reframe e b v)

theorem slice_mass :
    ‖slice e b c v‖^2 = ∑ x, ‖v x‖^2 := by
  rw [slice,pack_norm,reframe_total]

omit [Fintype X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem slice_assoc :
    assocIsometry ℝ E E F (slice e b c v) =
      pack (b.tensorProduct c) (fun p => v (e.symm p)) := by
  simp only [slice,reframe,pack,Fintype.sum_prod_type,TensorProduct.sum_tmul,
    map_sum,OrthonormalBasis.tensorProduct_apply]
  rw [sum_comm]
  rfl

theorem slice_cov :
    marginal (assocIsometry ℝ E E F (slice e b c v)) = mat (raw v) := by
  rw [slice_assoc,pack_cov]
  unfold raw
  rw [e.symm.sum_comp (fun x => v x ⊗ₜ[ℝ] v x)]

end Sketch
end BGT.Gap.Power.Rotations
