/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontUniformScalar

/-! The selected complement has uniformly improved scalar approximation for all permitted tests. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


theorem Selected.scalar (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (n : ‖vec W‖ ≤ 1)
    (move : Fixed (relatives v B) id W (testScale t * rankTime t k η i)) :
    ∃ a b c d : ℝ, RankError (Pᗮ.starProjection *
      (W - (((a • (1:E →L[ℝ] E) + b • J) + c • K) + d • (J*K))))
      (t^31500000) ((testScale t)^3)⁻¹ := by
  have keep := d.keep z.room.1 cap sub
  obtain ⟨a,e,f,g,h⟩ := z.controls keep n (d.precision z stop) move
  refine ⟨a,e,f,g,d.rank_error z cap stop sub n move (z.units.scaled a e f g) ?_ h⟩
  intro U hx
  have q := rel_sub keep.1 hx
  exact scalar_term (central_rel z.left q) (central_rel z.right q) _ _ _ _


end Front
end BGT.Gap.Power.Rotations
