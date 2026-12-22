/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankPacking
public import PowerGap.FixedScales

/-! The long pass allows arbitrary adjusted scales. The cardinality scale may grow without any restriction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch



set_option exponentiation.threshold 25000000
variable {Q T u m t : ℕ}
def PackingRange (Q : ℕ) :=
  ∀ t ≥ Q, ∀ u ≥ t, CoveredProducts (2^(t^1549998)) (t^3000000) (2^(u^4550000)) (u^4550004)

theorem PackingRange.rotation (step : PackingRange Q) (big : 6000003 ≤ Q)
    (large : Q ≤ t) :
    RotationPacking (2^(t^1550000)) (t^3000000) (2^(t^4550000)) := by
  apply fixed_upgrade (r := 2275000) (j := 725001) (l := 824996) (by omega) (by decide)
    (by omega) (by omega) (by decide) (by decide)
  intro i _ u y F _ _ _ _ W B dim size sep _ cover
  exact step t large u y.lower W B dim size sep cover

end Sketch
end BGT.Gap.Power.Rotations
