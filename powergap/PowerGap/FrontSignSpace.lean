/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSignAxis

/-! Subgaussian coordinates on a unit sphere in the good subspace. -/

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


theorem sign_space (P : Submodule ℝ E) (h : 0 < finrank ℝ P)
    (x : E) (a : ℝ) :
    ∃ v : (Fin (finrank ℝ P) → Bool) → E,
      (∀ w, v w ∈ P ∧ ‖v w‖ = ‖x‖) ∧
      ∀ y : E, ‖y‖ ≤ 1 →
        ∑ w, exp (a*⟪v w,y⟫) ≤
          (Fintype.card (Fin (finrank ℝ P) → Bool):ℝ)*exp (a^2*‖x‖^2/(finrank ℝ P:ℝ)) := by
  let e := stdOrthonormalBasis ℝ P
  let z := (finrank ℝ P:ℝ)
  have hp : 0 < z := by unfold z; exact_mod_cast h
  let c := ‖x‖ / √z
  let v (w : Fin (finrank ℝ P) → Bool) := c • signAxis e w
  refine ⟨fun w => v w,fun w => ⟨(v w).prop,?_⟩,?_⟩
  · change ‖c • signAxis e w‖ = ‖x‖
    have g := congrArg Real.sqrt (sign_axis_norm e w)
    rw [sqrt_sq (norm_nonneg _)] at g
    rw [norm_smul,g,Real.norm_of_nonneg (show 0 ≤ c by unfold c; positivity)]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne'
  intro y u
  have n : ‖P.orthogonalProjectionOnto y‖ ≤ 1 := (P.norm_starProjection_apply_le y).trans u
  have b := sign_axis_exp e n a c
  rw [show (a*c)^2 = a^2*‖x‖^2/z by
    unfold c
    rw [mul_pow,div_pow,sq_sqrt hp.le,mul_div_assoc]] at b
  refine le_trans ?_ b
  apply sum_le_sum
  intro w _
  change exp (a*⟪(v w : E),y⟫) ≤ exp (a*⟪(v w : E),P.starProjection y⟫)
  rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr (v w).prop]

end Front
end BGT.Gap.Power.Rotations
