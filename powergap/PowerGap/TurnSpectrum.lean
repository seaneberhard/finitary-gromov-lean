/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TurnBands
public import PowerGap.ProjectionProduct

/-! Truncate the product using the positive operator X*X. Its squared Hilbert–Schmidt norm is at most that of X. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct Submodule

set_option exponentiation.threshold 25000000

variable {t : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {Y : E ⊗[ℝ] E}
  {V W : Rot E} {P : Submodule ℝ E} {δ : ℝ}

theorem tilt_gram (D : E →L[ℝ] E) (h : ‖D‖ ≤ 1) :
    ‖vec (adjoint D*D)‖^2 ≤ ‖vec D‖^2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [vec_norm b,vec_norm b]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  exact ((adjoint D).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    ((adjoint.norm_map _).le.trans h))

theorem tilt_gram_symm (D : E →L[ℝ] E) :
    (adjoint D*D).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪adjoint D (D x),y⟫ = ⟪x,adjoint D (D y)⟫
  rw [adjoint_inner_left,adjoint_inner_right]

theorem turn_spectrum (big : 6000001 ≤ t) (h : ‖D‖ ≤ 1)
    (size : ‖vec D‖^2*(power t 390)^(turns t (finrank ℝ E)) ≤ finrank ℝ E) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q * t^(turnRank t (finrank ℝ E)) ≤ finrank ℝ E ∧
      ‖D * Qᗮ.starProjection‖ ≤ 1/100000000 := by
  have y : ‖vec (adjoint D * D)‖^2 * power t ((turnRank t (finrank ℝ E))+8) ≤ finrank ℝ E := by
    rw [slot_power] at size
    exact (mul_le_mul (tilt_gram D h) (power_mono big (turns_target t _))
      (power_pos big _).le (sq_nonneg _)).trans size
  obtain ⟨Q,rk,cut⟩ := tilt_discard big (tilt_gram_symm D) y
  refine ⟨Q,rk,le_trans ?_ (turn_fine big (by decide : 2 ≤ 2))⟩
  apply le_of_sq_le_sq _ (inv_nonneg.mpr (power_pos big _).le)
  rw [← norm_gram,transpose_mul,proj_adj,mul_assoc,← mul_assoc (adjoint D),inv_pow,slot_power]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    Qᗮ.starProjection_norm_le).trans cut)

end Sketch
end BGT.Gap.Power.Rotations
