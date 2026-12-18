/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PositiveSum

/-! Three occurrences of a marginal. Separate coincident indices before applying a uniform estimate to the distinct triples. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

theorem cubic_split [DecidableEq I] (f : I → I → I → ℝ) (pd : 0 ≤ δ)
    (same : ∀ i, 0 ≤ f i i i)
    (distinct : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f i j k ≤ δ) :
    ∑ i, ∑ j, ∑ k, f i j k ≤
      (∑ i, ∑ k, f i i k) + (∑ i, ∑ j, f i j i) + (∑ i, ∑ j, f i j j) +
      (Fintype.card I:ℝ)^3*δ := by
  have a (i j k : I) : f i j k ≤
      (if j = i then f i i k else 0) + (if k = i then f i j i else 0) +
      (if k = j then f i j j else 0) + δ := by
    by_cases ji : j = i
    · subst j
      by_cases ki : k = i
      · subst k; simp only [ite_true]; linarith only [same i,pd]
      simp only [ite_true,ite_eq_right ki]; linarith only [pd]
    by_cases ki : k = i
    · subst k; simp only [ite_eq_right ji,ite_true,ite_eq_right (Ne.symm ji)]; linarith only [pd]
    by_cases kj : k = j
    · subst k; simp only [ite_eq_right ji,ite_true]; linarith only [pd]
    simp only [ite_eq_right ji,ite_eq_right ki,ite_eq_right kj,zero_add]
    exact
      (distinct i j k (Ne.symm ji) (Ne.symm ki) (Ne.symm kj))
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => a i j k).trans ?_
  simp only [sum_add_distrib,← ite_sum_zero, sum_ite_eq',mem_univ,ite_true,
    sum_const,card_univ,nsmul_eq_mul]
  ring_nf
  exact le_rfl

omit [FiniteDimensional ℝ E] in
theorem sum_third (A : I → E →L[ℝ] E)
    (one : ‖x‖ = 1) (e : (∑ i, A i) x = c • x) :
    ∑ i, ∑ j, ∑ k, ⟪A i x,A j (A k x)⟫ = c^3 := by
  simp only [← inner_sum,← map_sum,← sum_apply,e,map_smul,real_inner_smul_right]
  simp only [← mul_sum,← inner_sum,← sum_inner,← sum_apply,e,real_inner_smul_right,
    real_inner_smul_left,real_inner_self_eq_norm_sq,one]
  ring

end Sketch
end BGT.Gap.Power.Rotations
