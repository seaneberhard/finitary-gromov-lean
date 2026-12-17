/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankSkew

/-! Exact summation of conjugation by all the coordinate skew generators. -/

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

theorem expand_basis (x : E) : ∑ i, ⟪b i,x⟫ • b i = x := by
  simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr x

theorem units_id : ∑ i, rankOne ℝ (b i) (b i) = 1 := by
  ext x
  simp only [sum_apply,rankOne_apply,expand_basis]
  rfl

theorem trace_units (M : E →L[ℝ] E) :
    ∑ i, ∑ j, rankOne ℝ (b i) (b j) * M * rankOne ℝ (b j) (b i) =
      realTr M • (1 : E →L[ℝ] E) := by
  have h : ∑ j, ⟪b j,M (b j)⟫ = realTr M :=
    (sum_congr rfl (fun j _ => real_inner_comm _ _)).trans (realTr_basis b M).symm
  simp only [rank_sandwich,← sum_smul,h,← Finset.smul_sum,units_id]

variable [FiniteDimensional ℝ E]

theorem transpose_units (M : E →L[ℝ] E) :
    ∑ i, ∑ j, rankOne ℝ (b i) (b j) * M * rankOne ℝ (b i) (b j) = adjoint M := by
  ext x
  have a (i : I) :
      ∑ j, ⟪b j,M (b i)⟫ * ⟪b j,x⟫ = ⟪b i,adjoint M x⟫ := by
    simp_rw [real_inner_comm (M (b i)),b.sum_inner_mul_inner,adjoint_inner_right]
  simp only [sum_apply,rank_sandwich,smul_apply,rankOne_apply,smul_smul,← sum_smul,a,
    expand_basis]

theorem cross_product_sum (M : E →L[ℝ] E) :
    ∑ i, ∑ j, crossGen (b i) (b j) * M * crossGen (b i) (b j) =
      (1/2:ℝ) • (adjoint M - realTr M • (1 : E →L[ℝ] E)) := by
  have x := sum_comm.trans (transpose_units b M)
  have y := sum_comm.trans (trace_units b M)
  simp only [crossGen,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,sum_sub_distrib,
    ← Finset.smul_sum,transpose_units,trace_units,x,y]
  module

theorem cross_sum_translate (M A C : E →L[ℝ] E) :
    ∑ i, ∑ j, crossGen (b i) (b j) * M * (A * crossGen (b i) (b j) * C) =
      ((1/2:ℝ) • (adjoint (M*A) - realTr (M*A) • (1 : E →L[ℝ] E))) * C := by
  rw [← cross_product_sum b (M*A),sum_mul]
  simp only [sum_mul,mul_assoc]

theorem tau_cross_sum (M A C B D : E →L[ℝ] E) :
    ∑ i, ∑ j, tau (B * (crossGen (b i) (b j) * M *
      (A * crossGen (b i) (b j) * C)) * D) =
      (1/2:ℝ)*(tau (B * adjoint (M*A) * C * D) - realTr (M*A) * tau (B*C*D)) := by
  simp only [← map_sum,← sum_mul,← mul_sum,cross_sum_translate,smul_mul_assoc,
    mul_smul_comm,sub_mul,one_mul,mul_sub,map_smul,map_sub,smul_eq_mul]
  simp only [mul_assoc]

end Sketch
end BGT.Gap.Power.Rotations
