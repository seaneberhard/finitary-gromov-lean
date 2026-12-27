/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalEnd

/-! A single field-line coordinate controls all good columns with additive error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}


theorem line_control (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (p : 0 ≤ a) (c : GoodColumns J K Q M a)
    (h : x ∈ Qᗮ) (n : ‖x‖ = 1) (g : v ∈ Qᗮ) (e : ‖v‖ = 1) :
    ‖M x‖ ≤ ‖(fieldLine J K v).starProjection (M v)‖ + 9*a := by
  have l : ‖(fieldLine J K x).starProjection (M x)‖ ≤
      ‖(fieldLine J K v).starProjection (M v)‖ + 8*a := by
    refine unit_detect (by positivity) (starProjection_apply_mem _ _) ?_
    intro y r t
    rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr r]
    obtain ⟨A,w,rfl,u⟩ := line_scalar s r n t
    have b := line_compare s f dim p c w u h g n e
    have j : |⟪M v,A v⟫| ≤ ‖(fieldLine J K v).starProjection (M v)‖ := by
      have z : ‖A v‖ ≤ 1 := mesh_contract u e.le
      have i := inner_estimate ((fieldLine J K v).starProjection (M v)) z
      rwa [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr (w.line _)] at i
    linarith only [j,b,abs_sub_abs_le_abs_sub ⟪M x,A x⟫ ⟪M v,A v⟫]
  have m := c x (field_free (Q:=Q) s (by rwa [f])) n
  unfold offLine at m
  have d := norm_add_le ((fieldLine J K x).starProjection (M x))
    ((fieldLine J K x)ᗮ.starProjection (M x))
  rw [starProjection_add_starProjection_orthogonal] at d
  linarith only [d,l,m]

end Front
end BGT.Gap.Power.Rotations
