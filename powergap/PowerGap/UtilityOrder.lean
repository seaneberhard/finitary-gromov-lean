/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Utility

/-! Increasing the quadratic penalty decreases the corresponding moment in the monotonicity pairing. Comparing with the untilted law also controls the total covariance. -/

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

theorem utility_mean (ν : Law F) (L : ℝ) (x g : F) (M : F ⊗[ℝ] F) :
    ν.mean (utility L x g M) = L*(⟪bary ν x,g⟫-⟪second ν x,M⟫) := by
  unfold utility
  rw [ν.factor,mean_sub,bary,second,ν.mean_inner,ν.mean_inner]

theorem output_mono (ν : Law F) (lp : 0 < L) (x g : F) (M N : F ⊗[ℝ] F) :
    ⟪output ν L x M g-output ν L x N g,M-N⟫ ≤ 0 := by
  have z := tilt_mono ν (utility L x g M) (utility L x g N)
  rw [mean_sub,mean_sub,utility_mean,utility_mean,utility_mean,utility_mean,
    ← mul_sub,← mul_sub] at z
  have y := (mul_le_mul_iff_right₀ lp).mp z
  unfold output posterior
  rw [inner_sub_left,inner_sub_right,inner_sub_right]
  linarith only [y]

theorem utility_advantage (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (g : F) (M : F ⊗[ℝ] F) :
    ⟪output ν L x M g,M⟫ ≤ ⟪second ν x,M⟫ + 2*‖g‖ := by
  have h := tilt_gain ν (utility L x g M)
  rw [utility_mean,utility_mean] at h
  have e := (mul_le_mul_iff_right₀ lp).mp h
  have v (ξ : Law F) : |⟪bary ξ x,g⟫| ≤ ‖g‖ := by
    rw [real_inner_comm]
    exact inner_estimate _ (bary_le _ p)
  unfold output posterior
  linarith only [e,(abs_le.mp (v ν)).1,(abs_le.mp (v (gibbs ν (utility L x g M)))).2]

theorem output_change_penalty (ν : Law F) (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) (g : F) (M N : F ⊗[ℝ] F) :
    ‖output ν L x M g-output ν L x N g‖ ≤ 4*L*‖M-N‖ := by
  simpa only [sub_self,norm_zero,zero_add,mul_assoc] using
    output_change (g := g) (h := g) (M := M) (N := N) ν lp p

theorem response_change_penalty (ν : Law F) (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) (g : F) (M N : F ⊗[ℝ] F) :
    ‖response ν L x M g-response ν L x N g‖ ≤ 4*L*‖M-N‖ := by
  simpa only [sub_self,norm_zero,zero_add,mul_assoc] using
    response_change (g := g) (h := g) (M := M) (N := N) ν lp p

end Sketch
end BGT.Gap.Power.Rotations
