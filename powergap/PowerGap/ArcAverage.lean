/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AverageMotion
public import PowerGap.RotationDistance

/-! Uniform power distances control the adjoint average without multiplying by the number of terms. -/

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

variable {L : ℕ}

omit [FiniteDimensional ℝ E] in
theorem turn_power (U V : Rot E) (k : ℕ) : (turn V U)^k = turn (V^k) U := by
  induction k with
  | zero => simp [turn]
  | succ k ih =>
    rw [pow_succ,ih,pow_succ,turn,turn,turn]
    group

omit [FiniteDimensional ℝ E] in
theorem motion_flat (l : 0 < L) (h : ∀ k < L, ‖(U^k) x-x‖ ≤ δ) :
    ‖((L:ℝ)⁻¹ • ∑ k ∈ range L, op (U^k)) x-x‖ ≤ δ := by
  have lp : (0:ℝ) < L := by positivity
  have g : ∑ _ ∈ range L, x = (L:ℝ) • x := by
    rw [sum_const,card_range,Nat.cast_smul_eq_nsmul]
  have e : (L:ℝ)⁻¹ • (∑ _ ∈ range L, x) = x := by
    rw [g,smul_smul,inv_mul_cancel₀ lp.ne',one_smul]
  rw [smul_apply,sum_apply]
  conv_lhs => arg 1; rhs; rw [← e]
  rw [← smul_sub,← sum_sub_distrib,norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [inv_mul_le_iff₀ lp]
  refine (norm_sum_le _ _).trans ?_
  exact (sum_le_sum (s := range L) (fun i hi => h i (mem_range.mp hi))).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])

theorem motion_conjugate (p : 0 < L)
    (h : ∀ k < L, separation ((turn W U)^k) ((turn W V)^k) ≤ δ) :
    ‖adAverage W L (point (U⁻¹*V))-point (U⁻¹*V)‖ ≤ δ := by
  unfold adAverage adSum
  simp only [map_pow adRot]
  refine motion_flat p (fun k hk => ?_)
  rw [← map_pow adRot,turn_relative,← turn_power,← turn_power]
  exact h k hk

end Sketch
end BGT.Gap.Power.Rotations
