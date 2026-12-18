/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SkewExpect

/-! The residual has small mean square without an auxiliary concentration theorem. -/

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
set_option exponentiation.threshold 1200000

omit [FiniteDimensional ℝ E] in
theorem square_trick {f g : Rot E → ℝ} {c : ℝ} (v : ∀ U, |f U| ≤ ε)
    (u : ∀ U, |g U-f U| ≤ η) (a : |law.mean (fun U => f U*g U)| ≤ c) :
    law.mean (fun U => (f U)^2) ≤ c + ε*η := by
  have h : |law.mean (fun U => f U*g U-(f U)^2)| ≤ ε*η := by
    apply expect_le_abs
    intro U
    rw [sq,← mul_sub,abs_mul]
    exact mul_le_mul (v U) (u U) (abs_nonneg _) ((abs_nonneg _).trans (v U))
  rw [expect_sub] at h
  linarith only [abs_le.mp h,abs_le.mp a]

theorem trace_budget {d r δ : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (hδ : δ ≤ d⁻¹*d⁻¹) (k : ℕ) :
    8*d * (δ + (k+1:ℝ)*(k+2)*16*d⁻¹*d⁻¹) +
      (k+1:ℝ)*8 * ((k+1:ℝ)*(8*(2*(4*r*d⁻¹)+d⁻¹))) ≤
        1024*(k+1:ℝ)^2*(r+1)*d⁻¹ := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add hδ le_rfl) (by positivity : (0:ℝ) ≤ 8*d)) le_rfl) ?_
  field_simp
  ring_nf
  gcongr <;> norm_num

variable [Nontrivial E]

theorem stride_dimension (big : 600001 ≤ t) (dim : finrank ℝ E ≤ t^300000) :
    (tower t 27000)⁻¹ ≤ (dR E)⁻¹ * (dR E)⁻¹ := by
  rw [← sq,inv_pow]
  apply inv_anti₀ (pow_pos dR_pos _)
  exact (pow_le_pow_left₀ (dR_nonneg E) (strong_dim big dim 4 (by decide)) 2).trans
    (tower_raise big (by decide) (by omega))

theorem trace_residual_square (big : 600001 ≤ t) (dim : finrank ℝ E ≤ t^300000)
    (a : MomentLaw law t Q J K) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ t^26620) :
    law.mean (fun U => (loopSum (units4 J K) B X (spun Z U) k)^2) ≤
      1024*(k+1:ℝ)^2*(dR Q+1)*(dR E)⁻¹ := by
  obtain ⟨P,h⟩ := shield Q (units4 J K)
  let c := stdOrthonormalBasis ℝ E
  have l := loop_weak c big dim a s h x z y small
  have b := square_trick
    (fun U => loopSum_bound (units4_bound s) y x (spun_small z U) k)
    (fun U => fullDiff_bound c (units4_bound s) h y x (spun_small z U) k) l
  exact b.trans (trace_budget dR_pos (dR_nonneg _) (stride_dimension big dim) k)

end Sketch
end BGT.Gap.Power.Rotations
