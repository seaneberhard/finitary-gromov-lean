/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProjectedSkew
public import PowerGap.TracePair

/-! Summing the two skew insertions. The main term factors into two normalized traces. -/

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

def skewSumTest (R : Fin 4 → E →L[ℝ] E) (P B M D : E →L[ℝ] E) : ℝ :=
  (-8*(dR E)⁻¹) * ∑ i, ∑ j, tau (B*crossGen (b i) (b j) *
    (M*tiltGen R P (crossGen (b i) (b j))*D))

omit [FiniteDimensional ℝ E] in
theorem interchange_three {T : Type} [Fintype T] (f : I → I → T → ℝ) :
    ∑ i, ∑ j, ∑ r, f i j r = ∑ r, ∑ i, ∑ j, f i j r := by
  rw [sum_comm (f := fun r i => ∑ j, f i j r)]
  exact sum_congr rfl fun i _ => sum_comm

theorem skewSumTest_exact (R : Fin 4 → E →L[ℝ] E) (P B M D : E →L[ℝ] E) :
    skewSumTest b R P B M D = ∑ i, adjustedPair (P*R i) B M D := by
  have e (C : E →L[ℝ] E) :
      tau (B*C*(M*tiltGen R P C*D)) =
      (1/4:ℝ) * ∑ i, tau (B * (C * M *
        (adjoint (P*R i) * C * (P*R i))) * D) := by
    simp only [tiltGen,mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul]
    simp only [mul_sum,sum_mul,map_sum,mul_assoc]
  unfold skewSumTest
  simp_rw [e]
  simp_rw [← Finset.mul_sum]
  rw [interchange_three,← mul_assoc,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [tau_cross_sum,adjustedPair,tracePair,tau_comm (adjoint _),tau_eq (M * _)]
  ring

theorem skewSumTest_bound (r : ∀ i, ‖R i‖ ≤ 1) (p : Shield Q R P ε)
    (y : ‖B‖ ≤ 1) (m : ‖M‖ ≤ 1) (d : ‖D‖ ≤ 1) :
    |skewSumTest b R P B M D - ∑ i, tracePair (R i) B M D| ≤
      4 * (2*ε+(dR E)⁻¹) := by
  rw [skewSumTest_exact,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    adjustedPair_change p.bound p.trace (r i) y m d).trans_eq (by simp [mul_add]))

end Sketch
end BGT.Gap.Power.Rotations
