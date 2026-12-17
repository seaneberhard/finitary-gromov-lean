/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LoopTest

/-! Real matrix units and contractive skew generators. Both trace estimates retain the reciprocal of dimension. -/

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

theorem Thin.left (h : Thin H ε) (x : ‖X‖ ≤ 1) : Thin (X*H) ε := by
  intro D d
  rw [← mul_assoc]
  exact h _ (mul_small d x)

theorem Thin.right (h : Thin H ε) (x : ‖X‖ ≤ 1) : Thin (H*X) ε := by
  intro D d
  rw [← mul_assoc]
  exact h.sandwich d x

theorem Thin.sub (h : Thin H ε) (x : Thin X η) : Thin (H-X) (ε+η) := by
  intro D d
  rw [mul_sub,map_sub]
  exact (abs_sub _ _).trans (add_le_add (h _ d) (x _ d))

theorem Thin.scale (h : Thin H ε) (s : ℝ) : Thin (s • H) (|s| * ε) := by
  intro D d
  rw [mul_smul_comm,map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h _ d) (abs_nonneg _)

omit [Fintype I] in
theorem Thin.sum (u : Finset I) (T : I → E →L[ℝ] E) (p : ∀ i ∈ u, Thin (T i) ε) :
    Thin (∑ i ∈ u, T i) (u.card*ε) := by
  intro D d
  rw [mul_sum,map_sum]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => p i hi D d).trans_eq (by simp))

theorem mul_rank (M : E →L[ℝ] E) (x y : E) :
    M*rankOne ℝ x y = rankOne ℝ (M x) y := by
  ext z
  change M (rankOne ℝ x y z) = _
  rw [rankOne_apply,map_smul,rankOne_apply]

theorem rank_sandwich (x y z w : E) (M : E →L[ℝ] E) :
    rankOne ℝ x y * M * rankOne ℝ z w = ⟪y,M z⟫ • rankOne ℝ x w := by
  rw [mul_rank]
  change rankOne ℝ (rankOne ℝ x y (M z)) w = _
  rw [rankOne_apply,map_smul,smul_apply]

def crossGen (x y : E) := (1/2:ℝ) • (rankOne ℝ x y - rankOne ℝ y x)

theorem cross_bound {x y : E} (a : ‖x‖ = 1) (c : ‖y‖ = 1) :
    ‖crossGen x y‖ ≤ 1 := by
  rw [crossGen,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_rankOne,norm_rankOne,a,c]
  norm_num

variable [FiniteDimensional ℝ E]

theorem rank_thin {x y : E} (a : ‖x‖ ≤ 1) (c : ‖y‖ ≤ 1) :
    Thin (rankOne ℝ x y) (dR E)⁻¹ := by
  intro D d
  rw [mul_rank,tau_eq,realTr_rank,abs_mul,abs_of_nonneg (inv_nonneg.mpr (dR_nonneg E))]
  apply mul_le_of_le_one_right (inv_nonneg.mpr (dR_nonneg E))
  rw [real_inner_comm]
  exact (inner_estimate _ c).trans ((D.le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) a).trans d))

theorem cross_thin {x y : E} (a : ‖x‖ = 1) (c : ‖y‖ = 1) :
    Thin (crossGen x y) (dR E)⁻¹ := by
  have h := ((rank_thin a.le c.le).sub (rank_thin c.le a.le)).scale (1/2)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2),show (1/2:ℝ)*((dR E)⁻¹+(dR E)⁻¹) =
    (dR E)⁻¹ by ring] at h
  exact h

theorem cross_skew (x y : E) : adjoint (crossGen x y) = -crossGen x y := by
  simp only [crossGen,map_smulₛₗ,map_sub,adjoint_rankOne]
  simp [← smul_neg,neg_sub]

end Sketch
end BGT.Gap.Power.Rotations
