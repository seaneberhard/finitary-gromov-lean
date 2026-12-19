/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinInner
public import PowerGap.TwinOuter

/-! All scalar insertions together contribute at most a constant times the inverse square root of the dimension at bounded order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (s : Finset I) (v : (I → D) → E)

variable (c : OrthonormalBasis (Twin s → D) ℝ F) {J K : E →L[ℝ] E}

omit [DecidableEq D] in
theorem twin_slot (jk : ScalarList J K)
    (harm : ∀ j y, PairHarmonic J K (reframe (splitAt j D) b v y))
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (j : Twin s) (m : UnitIndex J K) (X : Tail j D) :
    √(finrank ℝ E:ℝ) *
      |⟪insertPair b c j (unitTensor J K m) X,pack c (twinRows b s v)⟫| ≤ ‖X‖ := by
  by_cases q : ∃ i : s, twinHead i = j
  · obtain ⟨i,rfl⟩ := q
    rw [twin_inner b s v c i (harm _) m X,abs_zero,mul_zero]
    exact norm_nonneg _
  push Not at q
  refine (mul_le_mul_of_nonneg_left (twin_outer b s v c j q _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) norm)
    (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (norm_nonneg _) (unit_flat jk _)

omit [DecidableEq D] in
theorem twin_inserts (jk : ScalarList J K)
    (harm : ∀ j y, PairHarmonic J K (reframe (splitAt j D) b v y))
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (Twin s × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ)) :
    √(finrank ℝ E:ℝ) * ‖(inserts b c J K).starProjection (pack c (twinRows b s v))‖ ≤
      2*(Fintype.card (Twin s × UnitIndex J K):ℝ) := by
  let T := pack c (twinRows b s v)
  let L := inserts b c J K
  let H := L.starProjection T
  have h : H ∈ L := (L.orthogonalProjectionOnto T).prop
  have e : ⟪H,T⟫ = ‖H‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv => rhs; rhs; change L.starProjection T
    rw [← inner_starProjection_left_eq_right,L.starProjection_eq_self_iff.mpr h]
  by_cases z : H = 0
  · change _ * ‖H‖ ≤ _
    rw [z,norm_zero,mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr z)
  change √(finrank ℝ E:ℝ)*‖H‖*‖H‖ ≤ _ * ‖H‖
  rw [mul_assoc,← sq,← e]
  obtain ⟨X,ex⟩ := h
  have p (q : Twin s × UnitIndex J K) :
      √(finrank ℝ E:ℝ)*⟪insertPair b c q.1 (unitTensor J K q.2) (X q),T⟫ ≤ 2*‖H‖ := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      ((twin_slot b s v c jk harm norm _ _ _).trans ?_)
    exact (part_norm b c jk X pos small q).trans_eq (by rw [ex])
  have t := sum_le_sum fun q (_ : q ∈ univ) => p q
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at t
  conv => lhs; rhs; lhs; rw [← ex]
  change _ * ⟪∑ q : Twin s × UnitIndex J K, insertPair b c q.1 (unitTensor J K q.2) (X q),T⟫ ≤ _
  rw [sum_inner]
  exact t.trans_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations
