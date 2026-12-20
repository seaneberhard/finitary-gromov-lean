/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RotatedCell

/-! Trim the eigenspaces whose absolute eigenvalues exceed the inverse fourth power of the working parameter. -/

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

theorem tilt_discard {m : ℕ} (big : 6000001 ≤ t) (symm : D.toLinearMap.IsSymmetric)
    (small : ‖vec D‖^2 * power t (m+8) ≤ (finrank ℝ E : ℝ)) :
    ∃ P : Submodule ℝ E, finrank ℝ P * t^m ≤ finrank ℝ E ∧
      ‖D*Pᗮ.starProjection‖ ≤ (power t 4)⁻¹ := by
  have f := power_pos big 4
  obtain ⟨b,a,d⟩ := exists_diagonal symm
  let s : Finset (Fin (finrank ℝ E)) := {i | (power t 4)⁻¹ < |a i|}
  have lim : (s.card:ℝ)*((power t 4)⁻¹:ℝ)^2 ≤ ‖vec D‖^2 := by
    rw [vec_norm b]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun i _ _ => sq_nonneg ‖D (b i)‖))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => ?_
    rw [d.eval,norm_smul,Real.norm_eq_abs,b.orthonormal.norm_eq_one,mul_one]
    exact pow_le_pow_left₀ (by positivity) ((mem_filter.mp hi).2.le) _
  refine ⟨axis b s,?_,?_⟩
  · rw [axis_rank]
    have z : (s.card:ℝ) * power t m ≤ (finrank ℝ E:ℝ) := by
      refine le_trans ?_ small
      rw [inv_pow,← div_eq_mul_inv] at lim
      refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos (power_pos big 4) 2)).mp lim)
        (power_pos big _).le).trans_eq ?_
      rw [mul_right_comm,slot_power,mul_assoc,power_mul]
    unfold power at z
    exact_mod_cast z
  have k := d.residual s 0 (show (0:ℝ) ≤ (power t 4)⁻¹ by positivity)
    (fun i h => by simpa [s] using h)
  rw [zero_smul,sub_zero] at k
  rwa [← adjoint.norm_map,transpose_mul,proj_adj,d.adj]

end Sketch
end BGT.Gap.Power.Rotations
