/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramFee

/-! Frame constants for any distinguished index and for an index satisfying harmonicity. -/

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

variable {β : ℝ}

theorem basic_fee [Nonempty D] (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (q : Finset D) (T : (I → D) → ℝ)
    (ord : Fintype.card I ≤ finrank ℝ E) (i : I) :
    Fee b J K q T i 16 := by
  have x := clip_fee (b := b) (q := q) (i := i) (T := T) s pos q
    (fun v => clip_one b s pos v q) (fun _ _ _ _ => rfl)
  have k : (Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (Nat.cast_pos.mpr pos)]
    exact_mod_cast ord
  intro B
  apply (x B).trans
  apply mul_le_mul_of_nonneg_right _ (cut_nonneg _ _ _)
  have m := pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1:ℝ)) k) 2
  linarith only [m]

theorem harmonic_fee [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (h : Aligned b q (forbidden J K Q)) (g : HarmAt b J K T i) :
    Fee b J K q T i (4*((qᶜ.card+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2) := by
  rw [add_mul]
  refine clip_fee s pos qᶜ (fun v => clip_area b s pos v qᶜ) ?_
  intro j hj B v
  rw [cancel_blocks s h v i j T (g j hj v),cut_neg]

theorem rule_sharp [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (m : S.card ≤ H) (hi : i ∈ S) :
    pureCut q S T ≤ 256*S.card*incident b J K q T i (S.erase i) +
      32*((finrank ℝ E:ℝ)⁻¹*(faces q T S + S.card*pureCut q (S.erase i) T)) + 2*ε := by
  apply absorb_row (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩))
    (tested_at g m hi) (total_within b J K q T ⟨i,hi⟩ le_rfl _)
  rw [← mul_assoc]
  exact total_across b s pos q T ⟨i,hi⟩



end CutGram

end Sketch
end BGT.Gap.Power.Rotations
