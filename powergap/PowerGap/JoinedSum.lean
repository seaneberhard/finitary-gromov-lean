/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SkewProduct
public import PowerGap.SkewCoefficient

/-! After the integration identities have been summed, only the absolute value of the sum of the errors is needed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

def tiltLinear (R : Fin 4 → E →L[ℝ] E) (P : E →L[ℝ] E) :
    (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) where
  toFun H := tiltGen R P H
  map_add' H G := by simp only [tiltGen,mul_add,add_mul,sum_add_distrib,smul_add]
  map_smul' c H := by
    simp only [tiltGen,mul_smul_comm,smul_mul_assoc,← Finset.smul_sum,RingHom.id_apply]
    exact smul_comm _ _ _

variable [Nontrivial E]

theorem tilted_trace_thin (r : ∀ i, ‖R i‖ ≤ 1) (p : ‖P‖ ≤ 1) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    Thin (∑ i, ∑ j, tau (X*crossGen (b i) (b j)*Y) •
      tiltGen R P (crossGen (b i) (b j))) (dR E)⁻¹ := by
  have h := tiltGen_thin r p (trace_cross_thin b x y)
  change Thin (tiltLinear R P _) _ at h
  simp only [map_sum,map_smul] at h
  exact h

theorem joined_double (law : Law E) (f : Rot E → ℝ)
    (g : I → I → Rot E → ℝ)
    (a : ∀ i j, |law.mean (fun U => g i j U + f U *
      localDiff R P B X (spun Z U) k (crossGen (b i) (b j)))| ≤ ε)
    (cost : ∀ U, |∑ i, ∑ j, g i j U| ≤ η) :
    |law.mean (fun U => f U * fullDiff b R P B X (spun Z U) k)| ≤
      8*dR E*ε + 8*(dR E)⁻¹*η := by
  have h := expect_double b law _ a
  have l : |law.mean (fun U => (-8*(dR E)⁻¹) * ∑ i, ∑ j, g i j U)| ≤ 8*(dR E)⁻¹*η := by
    apply expect_le_abs
    intro U
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 8),abs_of_pos (inv_pos.mpr dR_pos)]
    exact mul_le_mul_of_nonneg_left (cost U)
      (mul_nonneg (by norm_num) (inv_nonneg.mpr (dR_nonneg E)))
  simp only [sum_add_distrib,mul_add,Law.mean_add,← mul_sum] at h
  have p := (abs_sub _ _).trans (add_le_add h l)
  rw [add_sub_cancel_left] at p
  simp only [fullDiff,mul_left_comm (f _) (-8*(dR E)⁻¹)] at p ⊢
  exact p

end Sketch
end BGT.Gap.Power.Rotations
