/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontIncrement

/-! Two equivalent estimates for approximate inclusion and the effect on dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}


structure AlmostIn (P C : Submodule ℝ E) (δ : ℝ) : Prop where
  pos : 0 ≤ δ
  small : δ ≤ 1/4
  inwards : ∀ x ∈ P, ‖Cᗮ.starProjection x‖ ≤ δ*‖x‖
  outwards : ∀ x ∈ Cᗮ, ‖P.starProjection x‖ ≤ δ*‖x‖

theorem contained (cap : Captures D id r η δ C)
    (lo : 0 ≤ δ) (hi : δ ≤ 1/4) (rank : finrank ℝ P ≤ r)
    (fix : Fixed D id P.starProjection η) : AlmostIn P C δ :=
  ⟨lo,hi,fun _ hx => cap.dual rank fix hx lo,fun _ hx => cap.unit rank fix hx⟩

theorem proj_mem (P : Submodule ℝ E) (x : E) : P.starProjection x ∈ P :=
  (P.orthogonalProjectionOnto x).prop

theorem proj_zero (h : x ∈ P) : Pᗮ.starProjection x = 0 := by
  rw [starProjection_apply_eq_zero_iff,orthogonal_orthogonal]
  exact h

theorem perp_zero (h : x ∈ Pᗮ) : P.starProjection x = 0 :=
  (starProjection_apply_eq_zero_iff _).mpr h

theorem proj_lower (P : Submodule ℝ E) (x : E) :
    ‖x‖ ≤ ‖P.starProjection x‖ + ‖Pᗮ.starProjection x‖ :=
  (congrArg norm (starProjection_add_starProjection_orthogonal (K:=P) x)).symm.le.trans
    (norm_add_le _ _)

theorem AlmostIn.upper (a : AlmostIn P C δ) (hx : x ∈ P) :
    ‖x‖ ≤ 2*‖C.starProjection x‖ := by
  linarith only [a.inwards _ hx,proj_lower C x,mul_le_mul_of_nonneg_right a.small
    (norm_nonneg x),norm_nonneg x]

theorem AlmostIn.inf (a : AlmostIn P C δ) : P ⊓ Cᗮ = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot,← norm_le_zero_iff]
  have b := a.upper hx.1
  rw [perp_zero hx.2,norm_zero,mul_zero] at b
  exact b


end Front
end BGT.Gap.Power.Rotations
