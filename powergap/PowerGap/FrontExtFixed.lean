/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontExtOff

/-! The exact nested exceptional spaces have commutator error at most nine times the larger input error. -/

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


theorem orthogonal_projection_sum (sep : Q ≤ Pᗮ) :
    (P ⊔ Q : Submodule ℝ E).starProjection = P.starProjection + Q.starProjection := by
  ext x
  have f := orthogonal_parts sep (proj_mem (P ⊔ Q) x)
  rw [proj_nested le_sup_left,proj_nested le_sup_right] at f
  exact f.symm

theorem AlmostIn.extra_fixed (a : AlmostIn P C δ) (e : 0 ≤ η)
    (fp : Fixed D id P.starProjection η) (fc : Fixed D id C.starProjection η) :
    Fixed D id (extra P C).starProjection (8*η) := by
  intro X hx
  rw [show 8*η=2*(4*η) by ring]
  exact two_sides (by positivity)
    (fun _ h => a.motion (fp _ hx) (fc _ hx) h)
    (fun _ h => a.off e (fp _ hx) (fc _ hx) h)

theorem AlmostIn.merge_fixed (a : AlmostIn P C δ) (e : 0 ≤ η)
    (fp : Fixed D id P.starProjection η) (fc : Fixed D id C.starProjection η) :
    Fixed D id (mergeSpace P C).starProjection (9*η) := by
  intro X hx
  have f := a.extra_fixed e fp fc X hx
  rw [mergeSpace,orthogonal_projection_sum extra_perp,commError,add_mul,mul_add,
    add_sub_add_comm,show 9*η=η+8*η by ring]
  exact (norm_add_le _ _).trans (add_le_add (fp _ hx) f)


end Front
end BGT.Gap.Power.Rotations
