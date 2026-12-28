/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwinPacking
public import PowerGap.FrontThirdPacking
public import PowerGap.FrontSixthPacking
public import PowerGap.PaceOrbitExclusion
public import PowerGap.PriorPacking

/-! Both preliminary inputs are available in the earlier stages of the proof. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem earlier_exact : Earlier Pace.Sketch.divisorBase :=
  fun _ h _ y => Pace.Sketch.uniform_packing h y le_rfl

theorem prior_exact : Prior priorParam 1506598 4506600 :=
  fun _ h _ y => covered_products_exact h y

theorem packing_unconditional :
    ∃ T : ℕ, 120000000 ≤ T ∧ ∀ t ≥ T,
      RotationPacking (2^(t^27188000)) (t^63438669) (2^(t^90626670)) :=
  sixth_above earlier_exact prior_exact

end Front
end BGT.Gap.Power.Rotations
