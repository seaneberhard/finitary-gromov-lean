/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SteadyLedger
public import PowerGap.DiagonalSum
public import PowerGap.DiagonalCharge

/-! The variance bound with the squared exceptional proportion for every remainder. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}

variable {β : ℝ}

theorem diagonal_close [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E)
    (h : Aligned b q (forbidden J K Q)) (harm : HarmAt b J K T i)
    {η δ u : ℝ} (c : Ledger H β (finrank ℝ E) (Fintype.card I) 0 η) (ud : η ≤ δ)
    (mask : energy (slotGate qᶜ i T) ≤ u)
    {ε' : ℝ} (g' : Tested b J K q H ε' (slotGate qᶜ i T)) (err' : 2*ε' ≤ ((2:ℝ)^H)⁻¹)
    (pay : β*(qᶜ.card+Fintype.card I:ℝ)^2*(finrank ℝ E:ℝ)⁻¹*u^2 ≤ δ)
    (low : (finrank ℝ E:ℝ)*(2*ε) ≤ 1)
    (tail : (finrank ℝ E:ℝ)*weight (2*β) (dust (I := I) H) ≤ η) :
    (finrank ℝ E:ℝ) * weight β (surplus (mark i (values q T))) ≤ 10000000*δ := by
  have p := c.base
  have np : 0 ≤ 2*β := by positivity
  have e := (le_mul_of_one_le_left (weight_pos np (dust_pos (I := I) H)) c.size).trans tail
  obtain ⟨_,y⟩ := ordinary_small s pos g norm err ord np c.price
    (e.trans (c.tiny.trans (by norm_num)))
  have w' := restricted_square s pos g' ((gate_energy _ _ _).trans norm) err' ord np c.price mask
  have v := steady_sum s pos g norm err (diagonal_incident s pos h harm np w') p
  have small : weight (2*β) (surplus (values q T)) ≤ 51001*η :=
    y.trans (by linarith only [c.cost,e])
  have jp : (1:ℝ) ≤ Fintype.card I := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩ : 0 < Fintype.card I)
  have rank : (qᶜ.card:ℝ) ≤ finrank ℝ E := by
    exact_mod_cast (card_le_univ qᶜ).trans_eq (Module.finrank_eq_card_basis b.toBasis).symm
  have cost := c.restricted_pay (by positivity) rank jp (by exact_mod_cast ord) ud pay tail
    (weight_pos np (dust_pos (I := I) H))
  have w := (mul_le_mul_of_nonneg_left (weight_dust_le (I := I) H p)
    (Nat.cast_nonneg (finrank ℝ E))).trans tail
  apply c.steady (weight_pos p (surplus_pos (mark_pos i (values_pos q T)))) w ud cost
    small (mark_zero s pos g norm c.level i) low
  rw [weight_surplus,sub_add_cancel] at *
  exact v



end CutGram

end Sketch
end BGT.Gap.Power.Rotations
