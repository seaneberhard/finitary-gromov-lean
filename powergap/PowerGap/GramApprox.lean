/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramShadow
public import PowerGap.GramLinks

/-! An estimate for the full masked tensor by all the contractions at one slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}

open Function

variable {j : {a // a ≠ i}}


omit [DecidableEq D] in
theorem projected_large (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card ({a // a ≠ i} × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (room : 8*(4*(finrank ℝ P:ℝ)+Fintype.card ({a // a ≠ i} × UnitIndex J K)) ≤
      (finrank ℝ E:ℝ))
    (G : E ⊗[ℝ] Tail i D) (g : G ∈ inserts b (tails i D) J K) :
    ‖G‖^2/4 ≤ ‖firstOp Pᗮ.starProjection G‖^2 := by
  have v := insertion_rank b (tails i D) s pos small P G g
  have low : ‖firstOp P.starProjection G‖ ≤ ‖G‖/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pos : (0:ℝ) < finrank ℝ E)
    linarith only [v,mul_le_mul_of_nonneg_right room (sq_nonneg ‖G‖)]
  rw [first_orth]
  have bd : ‖G‖/2 ≤ ‖G - firstOp P.starProjection G‖ := by
    linarith only [low,norm_le_norm_sub_add G (firstOp P.starProjection G)]
  linarith only [pow_le_pow_left₀ (by positivity) bd 2]

omit [DecidableEq D] in
theorem energy_sub (f g : (I → D) → ℝ) :
    energy (fun x => f x - g x) = energy f + energy g - 2*(∑ x, f x*g x) := by
  simp only [energy, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem masked_estimate [Nonempty D] (s : ScalarList J K)
    (h : Aligned b q (forbidden J K Q)) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card ({a // a ≠ i} × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (room : 8*(4*(finrank ℝ (forbidden J K Q):ℝ)+Fintype.card
      ({a // a ≠ i} × UnitIndex J K)) ≤ (finrank ℝ E:ℝ))
    (T H : E ⊗[ℝ] Tail i D) (a : H ∈ inserts b (tails i D) J K) :
    energy (shadow q (entries b i T)) ≤ 8*links b J K i (shadow q (entries b i T))
      + ‖firstOp Qᗮ.starProjection (T-H)‖^2 := by
  obtain ⟨G,g,eq⟩ := trim_insertions s h H a
  have e := shadow_error h T H G eq
  rw [energy_sub,entries_energy] at e
  simp only [masked_entry h, ← mul_assoc, overlap] at e
  linarith only [e, projected_large b s pos small room G g,
    test_insertions b s pos small (shadow q (entries b i T)) G g]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
