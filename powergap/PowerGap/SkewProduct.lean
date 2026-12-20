/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SkewMass

/-! Apply the product rule before estimating the sum over skew directions. -/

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

variable [Nontrivial E]

theorem collect_double (law : Law E) (f : Rot E → ℝ)
    (g : I → I → Rot E → ℝ)
    (a : ∀ i j, |law.mean (fun U => g i j U + f U *
      localDiff R P B X (spun Z U) k (crossGen (b i) (b j)))| ≤ ε)
    (cost : ∀ U, ∑ i, ∑ j, |g i j U| ≤ η) :
    |law.mean (fun U => f U * fullDiff b R P B X (spun Z U) k)| ≤
      8*dR E*ε + 8*(dR E)⁻¹*η := by
  have h := expect_double b law _ a
  have l : |law.mean (fun U => (-8*(dR E)⁻¹) * ∑ i, ∑ j, g i j U)| ≤ 8*(dR E)⁻¹*η := by
    apply expect_le_abs
    intro U
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 8),abs_of_pos (inv_pos.mpr dR_pos)]
    exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans (cost U)))
      (mul_nonneg (by norm_num) (inv_nonneg.mpr (dR_nonneg E)))
  simp only [sum_add_distrib,mul_add,Law.mean_add,← mul_sum] at h
  have p := (abs_sub _ _).trans (add_le_add h l)
  rw [add_sub_cancel_left] at p
  simp only [fullDiff,mul_left_comm (f _) (-8*(dR E)⁻¹)] at p ⊢
  exact p

theorem skew_rule (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1)
    (small : 10*k+17 ≤ momentOrder t (finrank ℝ E)) (i j : I) :
    ∃ g : Rot E → ℝ, (∀ U, |g U| ≤ (k+1:ℝ)*(k+2)*16*(dR E)⁻¹ *
        |tau (B*crossGen (b i) (b j)*altWord X (spun Z U) k)|) ∧
      |law.mean (fun U => g U + loopSum (units4 J K) B X (spun Z U) k *
        localDiff (units4 J K) P B X (spun Z U) k (crossGen (b i) (b j)))| ≤ (tower t 1164770)⁻¹ := by
  have c := cross_bound (b.orthonormal.1 i) (b.orthonormal.1 j)
  have r := cross_thin (b.orthonormal.1 i) (b.orthonormal.1 j)
  have h := p.tangent s (cross_skew _ _) c
  obtain ⟨v,u,w⟩ := h.loop_weight (k := k) big dim x z y (units4_bound s)
    (inv_nonneg.mpr (dR_nonneg E)) (tiltGen_thin (units4_bound s) p.bound r) (by omega)
  refine ⟨fun U => v U * tau (B*crossGen (b i) (b j)*altWord X (spun Z U) k),?_,?_⟩
  · intro U
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (w U) (abs_nonneg _)
  exact (u.mul (h.trace big dim x z (mul_small y c) k) big).mean big a
    (h.admissible _) (by omega)

end Sketch
end BGT.Gap.Power.Rotations
