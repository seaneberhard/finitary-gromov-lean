/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.QuarticTest

/-! Control the contribution of four disjoint partial sums by the common estimate for distinct indices. -/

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

omit [FiniteDimensional ℝ E] in
theorem disjoint_quartets {a b d e : Finset I} (pd : 0 ≤ δ)
    (ab : Disjoint a b) (ad : Disjoint a d) (bd : Disjoint b d)
    (ae : Disjoint a e) (be : Disjoint b e) (de : Disjoint d e)
    (distinct : ∀ i j k l, i ≠ j → i ≠ k → j ≠ k → i ≠ l → j ≠ l → k ≠ l →
      ‖A i * (A j * (A k * A l))‖ ≤ δ) :
    ‖(∑ i ∈ a, A i) * ((∑ j ∈ b, A j) * ((∑ k ∈ d, A k) * ∑ l ∈ e, A l))‖ ≤
      (Fintype.card I:ℝ)^4*δ := by
  classical
  have ne {u z : Finset I} {i j : I} (p : Disjoint u z) (h : i ∈ u) (g : j ∈ z) :
      i ≠ j := fun eq => disjoint_left.mp p h (eq.symm ▸ g)
  simp only [sum_mul,mul_sum]
  refine le_trans ?_ (show (∑ _l ∈ e, ∑ _k ∈ d, ∑ _j ∈ b, ∑ _i ∈ a, δ) ≤
      (Fintype.card I:ℝ)^4*δ from ?_)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => distinct i j k l
      (ne ab hi hj) (ne ad hi hk) (ne bd hj hk) (ne ae hi hl) (ne be hj hl) (ne de hk hl))
  simp only [sum_const,nsmul_eq_mul]
  rw [show (Fintype.card I:ℝ)^4*δ = (Fintype.card I:ℝ)*(Fintype.card I*
    (Fintype.card I*(Fintype.card I*δ))) by ring]
  gcongr <;> exact card_le_univ _

end Sketch
end BGT.Gap.Power.Rotations
