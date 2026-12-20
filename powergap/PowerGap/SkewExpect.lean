/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TraceResidual

/-! Summing the weighted differentiation estimates over an orthonormal basis. -/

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

section
omit [FiniteDimensional ℝ E] [Fintype I]
theorem expect_sum (law : Law E) (s : Finset I) (f : I → Rot E → ℝ) :
    law.mean (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, law.mean (f i) := by
  rw [← expect_eq,show (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, f i by ext; simp,map_sum]
  rfl

theorem expect_scale (law : Law E) (a : ℝ) (f : Rot E → ℝ) :
    law.mean (fun U => a*f U) = a * law.mean f := by
  exact map_smul (expect law) a f

theorem expect_sub (law : Law E) (f g : Rot E → ℝ) :
    law.mean (fun U => f U-g U) = law.mean f - law.mean g := by
  exact map_sub (expect law) f g

theorem expect_le_abs (law : Law E) {f : Rot E → ℝ} (u : ∀ U, |f U| ≤ ε) :
    |law.mean f| ≤ ε := expect_bound law u
end

variable [Nontrivial E]

include b in
theorem expect_double (law : Law E) (f : I → I → Rot E → ℝ)
    (h : ∀ i j, |law.mean (f i j)| ≤ ε) :
    |law.mean (fun U => (-8*(dR E)⁻¹) * ∑ i, ∑ j, f i j U)| ≤ 8*dR E*ε := by
  rw [expect_scale,abs_mul,expect_sum]
  simp_rw [expect_sum]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h i j))) (abs_nonneg _)).trans ?_
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 8),abs_of_pos (inv_pos.mpr dR_pos)]
  simp only [sum_const,card_univ,← finrank_eq_card_basis b.toBasis,nsmul_eq_mul]
  change 8*(dR E)⁻¹ * (dR E*(dR E*ε)) ≤ _
  exact (show 8*(dR E)⁻¹ * (dR E*(dR E*ε)) = 8*dR E*ε by
    field_simp [dR_pos.ne']).le

theorem expect_full (law : Law E) (R : Fin 4 → E →L[ℝ] E) (P B X Z : E →L[ℝ] E)
    (k : ℕ) (f : Rot E → ℝ)
    (v : ∀ i j, |law.mean (fun U => f U *
      localDiff R P B X (spun Z U) k (crossGen (b i) (b j)))| ≤ ε) :
    |law.mean (fun U => f U * fullDiff b R P B X (spun Z U) k)| ≤ 8*dR E*ε := by
  have w := expect_double b law _ v
  simp only [fullDiff,mul_left_comm (f _) (-8*(dR E)⁻¹),mul_sum] at w ⊢
  exact w

theorem loop_weak (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E)) :
    |law.mean (fun U => loopSum (units4 J K) B X (spun Z U) k *
      fullDiff b (units4 J K) P B X (spun Z U) k)| ≤ 8*dR E *
      ((tower t 1164770)⁻¹ + (k+1:ℝ)*(k+2)*16*(dR E)⁻¹*(dR E)⁻¹) := by
  apply expect_full
  intro i j
  have c := cross_bound (b.orthonormal.1 i) (b.orthonormal.1 j)
  have r := cross_thin (b.orthonormal.1 i) (b.orthonormal.1 j)
  have v := p.tangent s (cross_skew _ _) c
  exact v.loop_average big dim a x z y (units4_bound s) (inv_nonneg.mpr (dR_nonneg E))
    (tiltGen_thin (units4_bound s) p.bound r) c (r.left y) small

end Sketch
end BGT.Gap.Power.Rotations
