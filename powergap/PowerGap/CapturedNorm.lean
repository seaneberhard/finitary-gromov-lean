/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ResidualGeometry

/-! A quadratic test on the sample controls the projection onto the captured space with just one square root of the spectral loss. -/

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

variable [FiniteDimensional ℝ F]
open Submodule ContinuousLinearMap
variable {H Q Z : Submodule ℝ F} {η ε : ℝ}

def trial (H : Submodule ℝ F) (η : ℝ) (w z : F) : F ⊗[ℝ] F :=
  (2*η) • (H.starProjection z ⊗ₜ[ℝ] w) - (η^2) • dyad w

theorem trial_eval (H : Submodule ℝ F) (η : ℝ) (N : F ⊗[ℝ] F) (w z : F) :
    ⟪N,trial H η w z⟫ =
      2*η*⟪N,H.starProjection z ⊗ₜ[ℝ] w⟫-η^2*⟪N,dyad w⟫ := by
  rw [trial,inner_sub_right]
  exact congrArg₂ (fun x y : ℝ => x-y)
    (real_inner_smul_right N (H.starProjection z ⊗ₜ[ℝ] w) (2*η))
    (real_inner_smul_right N (dyad w) (η^2))

theorem trial_inner (H : Submodule ℝ F) (η : ℝ) (N : F ⊗[ℝ] F) (w z : F) :
    ⟪N,trial H η w z⟫ =
      2*η*⟪H.starProjection (mat N w),z⟫-η^2*⟪N,dyad w⟫ := by
  rw [trial_eval,inner_starProjection_left_eq_right,mat_inner]

theorem trial_dyad (w : F) (h : ⟪y,H.starProjection z⟫^2 ≤ a) (η : ℝ) :
    ⟪dyad y,trial H η w z⟫ ≤ a := by
  rw [trial_eval,dyad_inner]
  unfold dyad
  rw [inner_tmul]
  linarith only [h,sq_nonneg (η*⟪y,w⟫-⟪y,H.starProjection z⟫)]

omit [FiniteDimensional ℝ F] in
theorem captured_quadratic (p : 0 < η) (h : η*‖w‖^2 ≤ ⟪y,w⟫) :
    η*⟪y,w⟫ ≤ ‖y‖^2 := by
  have a : η*‖w‖ ≤ ‖y‖ := by
    rcases (norm_nonneg w).eq_or_lt with v|v
    · rw [← v,mul_zero]
      exact norm_nonneg _
    apply le_of_mul_le_mul_right _ v
    rw [mul_assoc,← sq]
    exact h.trans (real_inner_le_norm _ _)
  refine (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) p.le).trans ?_
  rw [mul_left_comm,sq]
  exact mul_le_mul_of_nonneg_left a (norm_nonneg _)

theorem captured_norm (p : 0 < η) (good : ∀ w ∈ H ⊓ Qᗮ, η*‖w‖^2 ≤ ⟪N,dyad w⟫)
    (test : ∀ w : F, ⟪N,trial H η w z⟫ ≤ a) :
    η*‖(captured H Q N).starProjection z‖^2 ≤ a := by
  let Z := captured H Q N
  obtain ⟨w,h,e⟩ := Z.starProjection_apply_mem z
  change H.starProjection (mat N w) = Z.starProjection z at e
  have u : ⟪N,dyad w⟫ = ⟪Z.starProjection z,w⟫ := by
    rw [← e,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr h.1,mat_inner]
    rfl
  have v := captured_quadratic p ((good w h).trans_eq u)
  have b := test w
  rw [trial_inner,u,e] at b
  have l : ⟪Z.starProjection z,z⟫ = ‖Z.starProjection z‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← inner_starProjection_left_eq_right Z (Z.starProjection z) z,
      starProjection_eq_self_iff.mpr (Z.starProjection_apply_mem z)]
  rw [l] at b
  change η*‖Z.starProjection z‖^2 ≤ a
  linarith only [b,mul_le_mul_of_nonneg_left v p.le]

end Sketch
end BGT.Gap.Power.Rotations
