/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FittedScale
public import PowerGap.AdjustedSample

/-! Unprojected spectral cut obtained by adding the exceptional space and one image of it. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open TensorProduct Submodule
variable {I D M₀ : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M₀]
  {t i h : ℕ} {big : 6000001 ≤ t} {A₀ : Type} [Finite A₀] [DecidableEq (Rot E)]
  {s : Finset A₀} {R : A₀ → Rot E} {Q : Submodule ℝ E}
  {v : (I → D) → E} {u : I → Table M₀ D}

set_option exponentiation.threshold 25000000

theorem fitted_cut (a : Ready big i h s R J K) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (norm : ∑ x, ‖v x‖^2 = 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : moves (relatives s R) id v (blockTrack t i h*tower t 1164960))
    (near : ‖sampled u (Qᗮ.starProjection ∘ v) - raw (Qᗮ.starProjection ∘ v)‖^2 ≤
      (power t 3000521)⁻¹ * samplingScale (power t 3000001) (finrank ℝ E)) :
    ∃ W : Submodule ℝ E, finrank ℝ W * t^508 ≤ finrank ℝ E ∧
      ‖defect (sampled u v) * Wᗮ.starProjection‖ ≤ (power t 4)⁻¹ := by
  have y := sampled_fitted (Y := adjustedSample Q u v) a norm flat fixed
    (by rwa [adjustedSample,add_sub_cancel_left])
  obtain ⟨P,r,c⟩ := tilt_discard (m := 511) big (adjusted_symmetric Q u v) y
  obtain ⟨W,w,e⟩ := adjusted_cut P Q u v c
  exact ⟨W,(Nat.mul_le_mul_right _ w).trans (fitted_rank big a.rank r rank),e⟩

end Sketch
end BGT.Gap.Power.Rotations
