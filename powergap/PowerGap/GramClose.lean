/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramLedger

/-! The weighted variance estimate for a tested tensor which is harmonic in one slot. -/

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

theorem close [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E)
    (h : Aligned b q (forbidden J K Q)) (harm : HarmAt b J K T i)
    {η : ℝ} (c : Ledger H β (finrank ℝ E) (Fintype.card I) qᶜ.card η)
    (low : (finrank ℝ E:ℝ)*(2*ε) ≤ 1)
    (tail : (finrank ℝ E:ℝ)*weight (2*β) (dust (I := I) H) ≤ η) :
    (finrank ℝ E:ℝ) * weight β (surplus (mark i (values q T))) ≤ 10000000*η := by
  have p := c.base
  have np : 0 ≤ 2*β := by positivity
  have e := (le_mul_of_one_le_left (weight_pos np (dust_pos (I := I) H)) c.size).trans tail
  obtain ⟨x,y⟩ := ordinary_small s pos g norm err ord np c.price
    (e.trans (c.tiny.trans (by norm_num)))
  have v := marked_sum s pos g norm err (harmonic_fee s pos h harm) p
  have w := (mul_le_mul_of_nonneg_left (weight_dust_le (I := I) H p)
    (Nat.cast_nonneg (finrank ℝ E))).trans tail
  apply c.reduce (weight_pos p (surplus_pos (mark_pos i (values_pos q T)))) w x
    (y.trans (by linarith only [c.cost,e])) (mark_zero s pos g norm c.level i) low
  rw [weight_surplus,sub_add_cancel] at *
  exact v

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
