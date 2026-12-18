/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CommonCut
public import PowerGap.BlockPurity

/-! A Hilbert–Schmidt bound for the product of two different contractions. The right hand side charges the two quadratic forms once. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D U A B C E : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Finset I} {v : (I → D) → E} {θ δ : ℝ}

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem mixed_cauchy (f : X → ℝ) (g : Y → ℝ) (h : X → Y → ℝ)
    (p : 0 ≤ θ) (cap : ∑ x, ∑ y, (h x y)^2 ≤ θ^2) :
    2*(∑ x, ∑ y, h x y * (f x * g y)) ≤
      θ*((∑ x, (f x)^2)+(∑ y, (g y)^2)) := by
  have k := sum_mul_sq_le_sq_mul_sq (univ : Finset (X × Y))
    (fun z => h z.1 z.2) (fun z => f z.1 * g z.2)
  simp only [Fintype.sum_prod_type,mul_pow,← mul_sum,← sum_mul] at k
  have a := k.trans (mul_le_mul_of_nonneg_right cap
    (by positivity : 0 ≤ (∑ x, (f x)^2)*(∑ y, (g y)^2)))
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [a,mul_nonneg (sq_nonneg θ)
    (sq_nonneg ((∑ x, (f x)^2)-(∑ y, (g y)^2)))]

variable {Z T : Type} [Fintype Z] [Fintype T]

theorem crossing (f : B → Z → ℝ) (g : A → T → ℝ)
    (k : A → Z → B → T → ℝ) (p : 0 ≤ θ)
    (cap : ∑ a, ∑ z, ∑ b, ∑ t, k a z b t ^ 2 ≤ θ^2) :
    2*(∑ a, ∑ b, ∑ z, ∑ t, k a z b t * (f b z * g a t)) ≤
      θ*((∑ b, ∑ z, (f b z)^2)+(∑ a, ∑ t, (g a t)^2)) := by
  have h : ∑ b, ∑ z, ∑ a, ∑ t, k a z b t ^ 2 ≤ θ^2 := by
    rw [sum_comm]
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm]
    exact cap
  have u := mixed_cauchy (fun x : B × Z => f x.1 x.2)
    (fun y : A × T => g y.1 y.2)
    (fun x y => k y.1 x.2 x.1 y.2) p (by simpa only [Fintype.sum_prod_type])
  simp only [Fintype.sum_prod_type] at u
  refine le_trans (le_of_eq ?_) u
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

end Sketch
end BGT.Gap.Power.Rotations
