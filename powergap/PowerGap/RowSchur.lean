/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RowLifting

/-! Small entrywise errors stay small under products of the padded list maps, in both row and column sums. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct
variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Rot E} {δ ε : ℝ}

variable [DecidableEq M] {h : I → M → D → ℝ}

omit [DecidableEq I] [Fintype D] [Fintype M] in
theorem rowCoeff_sub (h : I → M → D → ℝ) (y : I → M) (z : I → M ⊕ D) :
    |rowCoeff h y z-rowCoeff 0 y z| =
      ∏ i, |rowLift h i (y i) (z i)| - ∏ i, |rowLift (0 : I → M → D → ℝ) i (y i) (z i)| := by
  simp only [rowCoeff,← abs_prod]
  by_cases u : ∃ i d, z i = Sum.inr d
  · obtain ⟨i,d,r⟩ := u
    rw [prod_eq_zero (f := fun j => rowLift (0 : I → M → D → ℝ) j (y j) (z j))
      (mem_univ i) (by simp [r,rowLift]),sub_zero,abs_zero,sub_zero]
  have e (i : I) : rowLift h i (y i) (z i) = rowLift (0 : I → M → D → ℝ) i (y i) (z i) := by
    cases a : z i with
    | inl m => rfl
    | inr d => exact (u ⟨i,d,a⟩).elim
  simp only [e,sub_self,abs_zero]

theorem kernel_product {X : Type} [Fintype X] (f g : I → X → ℝ)
    (p : 0 ≤ ε) (fit : Fintype.card I * ε ≤ 1/2)
    (small : ∀ i, ∑ x, |g i x| ≤ 1)
    (near : ∀ i, |(∑ x, |f i x|) - (∑ x, |g i x|)| ≤ ε) :
    ∑ z : I → X, ((∏ i, |f i (z i)|) - ∏ i, |g i (z i)|) ≤
      2 * Fintype.card I * ε := by
  have q : 0 ≤ 1+ε := by linarith
  have a (i : I) : |(∑ x, |f i x|)| ≤ 1+ε := by
    rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
    linarith only [small i,(abs_le.mp (near i)).2]
  have b (i : I) : |(∑ x, |g i x|)| ≤ 1+ε := by
    rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
    linarith only [small i,p]
  have c := product_change univ (fun i => ∑ x, |f i x|) (fun i => ∑ x, |g i x|) p q a b
    (fun i => (near i).trans (le_mul_of_one_le_left p (by linarith)))
  rw [card_univ] at c
  have l : (1+ε) ^ Fintype.card I ≤ 2 := (short_power _ p fit).trans (by linarith)
  rw [sum_sub_distrib,← Fintype.prod_sum (fun i x => |f i x|),← Fintype.prod_sum (fun i x => |g i x|)]
  exact (le_trans (le_abs_self _) c).trans
    ((mul_le_mul_of_nonneg_left l (by positivity)).trans_eq (by ring))

theorem kernel_row (step : ∀ i m x, |h i m x| ≤ δ)
    (e : Fintype.card D * δ ≤ ε) (p : 0 ≤ ε) (fit : Fintype.card I * ε ≤ 1/2) (y : I → M) :
    ∑ z, |rowCoeff h y z-rowCoeff 0 y z| ≤ 2*Fintype.card I*ε := by
  simp only [rowCoeff_sub]
  apply kernel_product (fun i z => rowLift h i (y i) z)
    (fun i z => rowLift (0 : I → M → D → ℝ) i (y i) z) p fit
  · intro i
    rw [Fintype.sum_sum_type]
    simp [rowLift,diag,apply_ite abs]
  · intro i
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [rowLift,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,abs_zero,sum_const_zero,
      add_zero,add_sub_cancel_left]
    rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
    exact (sum_le_card_nsmul _ _ _ (fun x _ => step i (y i) x)).trans (by
      simpa only [card_univ,nsmul_eq_mul] using e)

omit [Fintype D] in
theorem kernel_column (step : ∀ i m x, |h i m x| ≤ δ)
    (e : Fintype.card M * δ ≤ ε) (p : 0 ≤ ε) (fit : Fintype.card I * ε ≤ 1/2) (z : I → M ⊕ D) :
    ∑ y, |rowCoeff h y z-rowCoeff 0 y z| ≤ 2*Fintype.card I*ε := by
  simp only [rowCoeff_sub]
  apply kernel_product (fun i y => rowLift h i y (z i))
    (fun i y => rowLift (0 : I → M → D → ℝ) i y (z i)) p fit
  · intro i
    cases z i <;> simp [rowLift,diag,apply_ite abs]
  · intro i
    cases z i with
    | inl m => simpa only [rowLift,Sum.elim_inl,sub_self,abs_zero] using p
    | inr d =>
      simp only [rowLift,Sum.elim_inr,Pi.zero_apply,abs_zero,sum_const_zero,sub_zero]
      rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
      exact (sum_le_card_nsmul _ _ _ (fun m _ => step i m d)).trans (by
        simpa only [card_univ,nsmul_eq_mul] using e)

end Sketch
end BGT.Gap.Power.Rotations
