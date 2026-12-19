/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramList

/-! Charges for internal and cross pairings involving a specified slot. -/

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


variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}


def charge (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (B : Finset I) (i j : I) :=
  ∑ v, pureCut q B (compress (clipped q (colours b J K v)) i j T)

theorem charge_nonneg (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (B : Finset I) (i j : I) : 0 ≤ charge b J K q T B i j :=
  sum_nonneg fun _ _ => cut_nonneg _ _ _

def costAt (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (S : Finset I) (i : S) (j : S ⊕ S) :=
  ∑ v, energy (compress (colours b J K v) (.inl i) j (doubled q S T))

theorem one_within [Nonempty D] (b : OrthonormalBasis D ℝ E)
    (J K : E →L[ℝ] E) (q : Finset D) (T : (I → D) → ℝ) {i j : S} (h : j ≠ i) (z : ℝ) :
    2*z*costAt b J K q T S i (.inl j) ≤ 4*pureCut q S T +
      z^2*charge b J K q T ((S.erase i.val).erase j.val) i.val j.val := by
  have k : j.val ∈ S.erase i.val := mem_erase.mpr ⟨fun w => h (Subtype.ext w),j.property⟩
  have w := sum_le_sum (s := univ) fun v _ =>
    within i.property k T q (colours b J K v) z
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at w
  exact w.trans (add_le_add (mul_le_mul_of_nonneg_right (small_colours J K)
    (cut_nonneg _ _ _)) le_rfl)

theorem one_across [Nonempty D] (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (q : Finset D) (T : (I → D) → ℝ) (i j : S) :
    costAt b J K q T S i (.inr j) ≤ 2*(finrank ℝ E:ℝ)⁻¹*
      (pureCut q (S.erase j.val) T + pureCut q (S.erase i.val) T) := by
  have w := sum_le_sum (s := univ) fun v _ =>
    across i.property j.property T q (colours b J K v)
      (inv_pos.mpr (Nat.cast_pos.mpr pos)) (colour_cost b s pos v)
  simp only [sum_const,card_univ,nsmul_eq_mul] at w
  rw [← mul_sum] at w
  have x := w.trans (mul_le_mul_of_nonneg_right (small_colours J K)
    (mul_nonneg (by positivity) (add_nonneg (cut_nonneg _ _ _) (cut_nonneg _ _ _))))
  unfold costAt
  linarith only [x]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
