/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RayOperator
public import PowerGap.CoreContraction

/-! A near-identity contraction absorbs at most a fixed part of the mean square on the good subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

omit [FiniteDimensional ℝ E] in
theorem unit_half_change (f : ‖A‖ ≤ 1) : ‖(1/2:ℝ) • (1-A)‖ ≤ 1 := by
  have e : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun x => by simp)
  have h := (norm_sub_le (1 : E →L[ℝ] E) A).trans (add_le_add e f)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [h]

theorem frame_half_change (A : E →L[ℝ] E) :
    ‖frame ((1/2:ℝ) • (1-A))‖^2 = ‖frame (A-1)‖^2/4 := by
  rw [frame,vec_smul,smul_comm,← frame,norm_smul,Real.norm_of_nonneg (by norm_num),
    mul_pow,frame_sub,frame_sub,norm_sub_rev]
  ring

variable [Nontrivial E]
theorem kernel_loss (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (f : ‖A‖ ≤ 1) (cost : ‖frame (A-1)‖^2 ≤ 1/32)
    (fee : dR E*(tower t 1164810)⁻¹ ≤ 1/32) (hx : x ∈ (forbidden J K Q)ᗮ) :
    ‖x‖^2 ≤ 4 * law.mean (fun U => ‖A (U⁻¹ x)‖^2) := by
  let B := (1/2:ℝ) • (1-A)
  have b : 2*‖frame B‖^2 + dR E*(tower t 1164810)⁻¹ ≤ 1/16 := by
    unfold B
    rw [frame_half_change]
    linarith only [cost,fee]
  have q := (ray_input big h s dim (unit_half_change f) hx).trans
    (mul_le_mul_of_nonneg_left b (sq_nonneg _))
  have u (U : Rot E) : ‖x‖^2 ≤ 2*‖A (U⁻¹ x)‖^2 + 8*‖B (U⁻¹ x)‖^2 := by
    let z := U⁻¹ x
    have v : A z + (2:ℝ) • B z = z := by
      simp only [B,smul_apply,sub_apply,smul_smul]
      norm_num
    have k := norm_add_le (A z) ((2:ℝ) • B z)
    rw [v,norm_smul,Real.norm_of_nonneg (by norm_num),show ‖z‖ = ‖x‖ from U⁻¹.norm_map _] at k
    change _ ≤ 2*‖A z‖^2 + 8*‖B z‖^2
    linarith only [pow_le_pow_left₀ (norm_nonneg _) k 2,sq_nonneg (‖A z‖-2*‖B z‖)]
  have v : law.mean (fun _ => ‖x‖^2) ≤
      law.mean (fun U => 2*‖A (U⁻¹ x)‖^2 + 8*‖B (U⁻¹ x)‖^2) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (u _) (law.pos _ hi)
  rw [Law.mean_const,Law.mean_add,expect_scale,expect_scale] at v
  unfold B at v
  linarith only [q,v]

end Sketch
end BGT.Gap.Power.Rotations
