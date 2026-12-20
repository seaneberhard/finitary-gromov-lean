/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProjectionError

/-! Removing the unknown scalar by testing the identity and the current product in the same mean. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

theorem tilt_linear (p : ‖X‖ ≤ 1) (m : ‖M‖ ≤ 1) (s : |θ| ≤ ‖M‖)
    (cut : ‖Qᗮ.starProjection*(M-θ • 1)‖ ≤ δ) {w : ℝ} (wp : 0 ≤ w)
    (fit : (2*(finrank ℝ Q:ℝ)+finrank ℝ E*δ)*w ≤ finrank ℝ E) :
    |(⟪vec X,vec (M*X)⟫ - θ*‖vec X‖^2)*w| ≤ (finrank ℝ E:ℝ) := by
  have a : ‖θ • (1 : E →L[ℝ] E)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (opNorm_le_bound _ zero_le_one
      fun x => by simp)).trans (s.trans m)
  have b := tilt_sharp p ((norm_sub_le _ _).trans (by linarith only [m,a])) cut wp fit
  rw [sub_mul,smul_mul_assoc,one_mul,vec_sub,vec_smul,inner_sub_right] at b
  erw [real_inner_smul_right (vec X) (vec X) θ,real_inner_self_eq_norm_sq] at b
  exact b

theorem tilt_effect {x y s d k w : ℝ} (dp : 0 < d) (wp : 0 ≤ w)
    (xp : 0 ≤ x) (lo : |(s-θ*d)*w| ≤ d) (hi : |(y-θ*x)*w| ≤ d)
    (cap : s ≤ k) : y*w*d ≤ k*w*x+d*x+d^2 := by
  have a := (abs_le.mp lo).1
  have b := (abs_le.mp hi).2
  linarith only [mul_le_mul_of_nonneg_right a xp,
    mul_le_mul_of_nonneg_right b dp.le,mul_le_mul_of_nonneg_right cap (mul_nonneg wp xp)]

theorem tilt_mean_effect (P : Submodule ℝ E)
    (dp : 0 < (finrank ℝ E:ℝ)) (p : ‖X‖ ≤ 1)
    (s : |θ| ≤ ‖law.mean (tilted P)‖)
    (cut : ‖Qᗮ.starProjection*(law.mean (tilted P)-θ • 1)‖ ≤ δ)
    {w : ℝ} (wp : 0 ≤ w)
    (fit : (2*(finrank ℝ Q:ℝ)+finrank ℝ E*δ)*w ≤ finrank ℝ E) :
    law.mean (fun U => ‖vec (tilted P U * X)‖^2)*w*finrank ℝ E ≤
      (finrank ℝ P:ℝ)*w*‖vec X‖^2+(finrank ℝ E:ℝ)*‖vec X‖^2+(finrank ℝ E:ℝ)^2 := by
  have one : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x => by simp
  have a := tilt_linear one (tilted_mean_norm law P) s cut wp fit
  have b := tilt_linear p (tilted_mean_norm law P) s cut wp fit
  rw [tilted_average,vec_id_sq] at a
  rw [tilted_average] at b
  refine tilt_effect dp wp (sq_nonneg _) a b (law.mean_le ?_)
  intro U
  rw [mul_one]
  exact tilted_rank P U

end Sketch
end BGT.Gap.Power.Rotations
