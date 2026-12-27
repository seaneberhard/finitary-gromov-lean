/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontScalarCycle

/-! Bounding the missed part of the normalized trace by relative codimension. -/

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



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]


theorem trace_small_side (M : E →L[ℝ] E) (P : Submodule ℝ E) :
    |realTr (M*P.starProjection)| ≤ dR P*‖M‖ := by
  change |realTr ((M.comp P.subtypeL).comp P.orthogonalProjectionOnto)| ≤ _
  rw [realTr_rect]
  refine (realTr_bound _).trans (mul_le_mul_of_nonneg_left ?_ (by unfold dR; positivity))
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  exact (P.norm_orthogonalProjectionOnto_apply_le (M (x:E))).trans (M.le_opNorm _)

theorem corner_error [Nontrivial E] (g : finrank ℝ Pᗮ*t^50000 ≤ finrank ℝ E)
    (tp : 0 < t) (M : E →L[ℝ] E) :
    |tau (M*Pᗮ.starProjection)| ≤ ((t:ℝ)^50000)⁻¹*‖M‖ := by
  have dp := dR_pos (E:=E)
  have a : dR Pᗮ*(t:ℝ)^50000 ≤ dR E := by unfold dR; exact_mod_cast g
  rw [tau_eq,abs_mul,abs_of_pos (inv_pos.mpr dp)]
  refine (mul_le_mul_of_nonneg_left (trace_small_side _ _) (inv_pos.mpr dp).le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [inv_mul_le_iff₀ dp,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact a

theorem trace_near [Nontrivial E] (g : finrank ℝ Pᗮ*t^50000 ≤ finrank ℝ E)
    (tp : 0 < t) (w : ‖M*P.starProjection‖ ≤ ε) :
    |tau M| ≤ ε + ((t:ℝ)^50000)⁻¹*‖M‖ := by
  have h : tau M = tau (M*P.starProjection) + tau (M*Pᗮ.starProjection) := by
    rw [axis_orthogonal_op,mul_sub,mul_one,map_sub,add_sub_cancel]
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add ((tau_bound _).trans w) (corner_error g tp M))

end Front
end BGT.Gap.Power.Rotations
