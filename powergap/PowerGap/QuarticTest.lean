/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BalancedPieces

/-! Estimate a product of four positive partial sums on a common approximate eigenvector. -/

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

theorem PosFamily.portion (p : PosFamily A θ) (s : Finset I) :
    ‖∑ i ∈ s, A i‖ ≤ ‖∑ i, A i‖ := by
  classical
  by_contra! h
  have sub : PosFamily (fun i : s => A i) θ := fun i => p i
  have eq : ∑ i : s, A i = ∑ i ∈ s, A i := sum_attach s A
  obtain ⟨y,n,e⟩ := sub.attain (show ‖∑ i, A i‖ < ‖∑ i : s, A i‖ by rw [eq]; exact h)
    (norm_nonneg _)
  rw [eq] at e
  have l : ∑ i ∈ s, ⟪A i y,y⟫ ≤ ∑ i, ⟪A i y,y⟫ :=
    sum_le_univ_sum_of_nonneg fun i => (p i).2.1 y
  rw [← sum_inner,← sum_apply,e,real_inner_smul_left,real_inner_self_eq_norm_sq,n,one_pow,
    mul_one,← sum_inner,← sum_apply] at l
  have d := (∑ i, A i).le_opNorm y
  rw [n,mul_one] at d
  refine h.not_ge (l.trans ((real_inner_le_norm _ _).trans ?_))
  rwa [n,mul_one]

omit [FiniteDimensional ℝ E] in
theorem quarter_next {T : E →L[ℝ] E} {y : E} {b r : ℝ} (cp : 0 ≤ c)
    (h : ‖T‖ ≤ c) (one : ‖T x-(c/4) • x‖ ≤ c/10000)
    (bp : 0 ≤ b) (v : ‖y-b • x‖ ≤ r) :
    ‖T y-(b*(c/4)) • x‖ ≤ c*r+b*(c/10000) := by
  rw [show T y-(b*(c/4)) • x = T (y-b • x)+b • (T x-(c/4) • x) by
    rw [map_sub,map_smul,smul_sub,smul_smul]; abel]
  refine (norm_add_le _ _).trans (add_le_add ((T.le_opNorm _).trans
    (mul_le_mul h v (norm_nonneg _) cp)) ?_)
  rw [norm_smul,Real.norm_of_nonneg bp]
  exact mul_le_mul_of_nonneg_left one bp

omit [FiniteDimensional ℝ E] in
theorem quarter_product {W X Y Z : E →L[ℝ] E} (cp : 0 ≤ c) (n : ‖x‖ = 1)
    (w : ‖W‖ ≤ c) (u : ‖X‖ ≤ c) (y : ‖Y‖ ≤ c)
    (aw : ‖W x-(c/4) • x‖ ≤ c/10000) (ax : ‖X x-(c/4) • x‖ ≤ c/10000)
    (ay : ‖Y x-(c/4) • x‖ ≤ c/10000) (az : ‖Z x-(c/4) • x‖ ≤ c/10000) :
    c^4 ≤ 512*‖W*(X*(Y*Z))‖ := by
  have a := quarter_next cp y ay (by positivity) az
  have b := quarter_next cp u ax (by positivity) a
  have d := quarter_next cp w aw (by positivity) b
  have f := (norm_le_norm_sub_add _ _).trans (add_le_add
    (show ‖(((c/4*(c/4))*(c/4))*(c/4)) • x-W (X (Y (Z x)))‖ ≤ _ by
      rw [norm_sub_rev]) ((W*(X*(Y*Z))).le_opNorm x))
  rw [norm_smul,Real.norm_of_nonneg (by positivity),n] at f
  linarith only [f,d,pow_nonneg cp 4]

end Sketch
end BGT.Gap.Power.Rotations
