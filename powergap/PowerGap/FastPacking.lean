/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Budgets
public import PowerGap.LateBudget

/-! The scale for the number of letters can be increased without paying for a larger ambient dimension at every step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000

theorem packed_by_depth {t : ℕ} (big : 600001 ≤ t)
    (test : ∀ u, ∀ tu : t ≤ u,
      LimitedExpansion (strong (big.trans tu)) (2^(u^236100)) (u^536254)) :
    RotationPacking (2^(t^236250)) (t^300000) (2^(t^536250)) := by
  apply fixed_upgrade (r := 268125) (j := 31876) (l := 204372) (by omega) (by decide)
    (by omega) (by omega) (by decide) (by decide)
  intro i hi u y F _ _ _ _ W B dim
  have p : 0 < t := by omega
  have cap := Nat.pow_le_pow_left y.lower 300000
  refine late_packing (a := strong (big.trans y.lower)) (p := 2^(t^236249)) (by positivity) (late_fit cap) (by positivity)
    ?_ ?_ ?_ (test u y.lower) W B dim
  · change widthAt (u^300000) 4 _ ≤ 1/2000
    unfold widthAt
    have h : 0 ≤ (↑(lateIndex (u^300000) (t^300000) (u^149955)):ℝ)/(u^300000:ℕ) :=
      by positivity
    linarith only [h]
  · unfold strong
    apply roomy_geometric
  intro k hk k'
  exact stage_floor (e := 85880) hk k' y (by omega) (by decide) (by decide) (by decide)
    hi (by decide) (by decide)

end Sketch
end BGT.Gap.Power.Rotations
