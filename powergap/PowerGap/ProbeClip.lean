/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LinearProbe

/-! Clipping the reward is inexpensive in the square of a linear probe. A bounded probe needs only the fourth moment of the Gaussian radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

open ContinuousLinearMap
variable {D X Y : F →L[ℝ] F} {f₁ f₂ : F → F}

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem probe_clip_point (ν : Law F) (lp : 0 < L) (M : F ⊗[ℝ] F) (p : ‖x‖ ≤ 1)
    (m : ‖X‖ ≤ 1) (g : F) :
    ⟪fieldAt ν L x M g,X g⟫^2 ≤ ⟪response ν L x M g,X g⟫^2+‖g‖^4/L^2 := by
  rcases le_total ‖g‖ L with q|q
  · rw [fieldAt,Function.comp_apply,reward_eq lp q]
    exact le_add_of_nonneg_right (by positivity)
  · refine (probe_point X g (response_le ν L M (reward L g) p)).trans
      ((mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) m)).trans
      (le_add_of_nonneg_of_le (sq_nonneg _) ?_))
    rw [le_div_iff₀ (by positivity),show ‖g‖^4 = ‖g‖^2*‖g‖^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp.le q _) (sq_nonneg _)

theorem probe_clip (ν : Law F) (lp : 0 < L) (M : F ⊗[ℝ] F) (p : ‖x‖ ≤ 1) (m : ‖X‖ ≤ 1) :
    probeSq (fieldAt ν L x M) X ≤ probeSq (response ν L x M) X + dR F*(dR F+2)/L^2 := by
  have a := probe_int (response_cont ν lp.le p M) (fun g => response_le ν L M g p) X
  have b := (gaussPow (F := F) 4).div_const (L^2)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (int_add a b) (.of_forall (probe_clip_point ν lp M p m))).trans ?_
  rw [integral_add a b,integral_div,gauss_radius_four]
  exact le_rfl

theorem response_skew [Nontrivial F] (ν : Law F) (lp : 0 < L)
    (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (sk : adjoint X = -X) (sm : (s*‖X‖)^2 ≤ a) (q : a < 1) :
    s^2 * probeSq (response ν L x M) X ≤ 1280+18*a^2*dR F := by
  rw [← probe_smul]
  apply skew_estimate (response_cont ν lp.le p M) (fun g => response_le ν L M g p)
    (potential_cont ν lp p M) (potential_plane ν lp x M) _ _ q
  · rw [map_smul,sk,smul_neg]
  · rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← mul_pow]
    exact sm

end Sketch
end BGT.Gap.Power.Rotations
