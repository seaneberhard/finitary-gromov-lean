/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BiasBudget
public import PowerGap.ThirdBias
public import PowerGap.BulkStrong

/-! A word with positive real trace and a small sum of absolute power traces, starting from a single relative letter in the prescribed bias range. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

set_option exponentiation.threshold 25000000
variable {t i h q n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)] {D : Finset (Rot E)}

def BiasedWord (t L : ℕ) (_J : E →L[ℝ] E) (W : Rot E) : Prop :=
  invPower t 623124 ≤ tau (op W) ∧ Disc.AtLevel t L W

end Sketch
end BGT.Gap.Power.Rotations
