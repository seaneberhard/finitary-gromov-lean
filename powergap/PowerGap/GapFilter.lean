/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SieveWidth

/-! A gap in scalar traces and the same gap for all the relevant powers allow a degree-two test on pairs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {δ ε : ℝ} {L l k t e j m n i a z : ℕ}
  {I : Type} {S : Finset I} {R : I → Rot E} {D : Finset (Rot E)}

set_option exponentiation.threshold 1200000

abbrev GapAt (t e i : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E) :=
  Early D J (arcThreshold t e) (invPower t (i+2))

theorem gap_room (big : 600001 ≤ t) (i : ℕ) :
    invPower t (i+2)+8*invPower t (i+2) ≤ invPower t (i+1) := by
  linarith only [invPower_gain big (by omega : i+1 < i+2) (by norm_num : (9:ℝ) ≤ 600001)]

theorem gap_tiny (big : 600001 ≤ t) (i : ℕ) : 2*invPower t (i+2) < 1 := by
  linarith only [invPower_tiny big (by omega : 1 ≤ i+2)]

variable [Nontrivial E]

theorem SafePair.gap_filter (p : SafePair t D J V) (big : 600001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : GapAt t e i D J) (lo : bias J V ≤ 1/100) (tr : invPower t (i+2) < |tau (op V)|)
    (fit : i+2 ≤ 23000) (small : 160970 ≤ a) (large : a ≤ 162150)
    (cap : j+5 ≤ 91630+a) :
    |angleFilter (2*t^a) 2 V| ≤ invPower t (i+1)^(finrank ℝ E*t^j) := by
  have up : |tau (op V)| ≤ bias J V := Complex.abs_re_le_norm (ctau J (op V))
  have u := openingPowers_two big
  have v := EarlyOrbit.mem p (by omega : 0 < openingPowers t) (arcLength_pos t)
  have h : 1/100 < bias J (V^2) := by
    by_contra! x
    exact tr.not_ge (up.trans (b.low v lo x))
  refine (EarlyOrbit.kill p s b h lo (arcLength_pos t) (by decide) u
    (invPower_pos big _) tr.le (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
    (arcThreshold_gap_at fit big scale.lo) (arcThreshold_few_at small big scale.lo scale.upto)
    (arcThreshold_space_at large big scale.lo scale.lower) (Nat.mul_div_le _ _)
    (inv_nonneg.mpr (tower_pos _ _).le) (inv_le_one_of_one_le₀ (tower_one _ _))
    (resonance_room_at fit big)).trans ?_
  exact resonance_decay_at big (scale.large big) cap (by omega)

theorem SafeFamily.gap_thin [Finite I] (p : SafeFamily t D J S R) (big : 600001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : GapAt t e i D J) (low : 3 ≤ z) (top : z ≤ 69460)
    (le : (tower t z)⁻¹ ≤ δ) (room : z+2+160970+1 ≤ j+4)
    (cap : ∀ T ⊆ S, ThinFamily T R J → T.card ≤ 2^(finrank ℝ E*t^(j+4))) :
    price S R δ ≤ 2^(finrank ℝ E*t^(j+5)) := by
  exact (EarlyFamily.cluster p s b (arcLength_pos t) (lt_of_lt_of_le (by decide : 0 < 2)
    (openingPowers_two big)) (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
    (arcThreshold_few_at le_rfl big scale.lo scale.upto) (inv_pos.mpr (tower_pos _ _))
    (sieveWidth_room big low top) (sieveWidth_fit big low) ((sieveWidth_small big low).trans le)
    cap).trans (sieveWidth_total big (finrank_pos (R := ℝ) (M := E)) room)

end Sketch
end BGT.Gap.Power.Rotations
