/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ClosingPilotTwoAscents
public import PowerGap.PilotPrelude

/-! Use successive disjoint intervals of word lengths. Each is long enough to pay for its own net entirely from the covering hypothesis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1500000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem no_design (t : ℕ) : ¬ DesignBlock t := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,_,_,_,d⟩
  exact two_ascents p d (w := 41849) (by decide) (by decide) (by decide)

/-- An asymmetric packing bound, with no induction on the dimension. -/
theorem projected_packing {T u m : ℕ} (scale : divisorBase ≤ T) (le : T ≤ u)
    (mp : 0 < m) (dim : m ≤ T^300001) :
    CoveredProducts (2^(T^66600)) m (2^(m*u^269999)) (u^570004) := by
  have b : 6000001 ≤ T := divisorBase_start.trans scale
  intro F _ _ _ _ W B
  exact rank_scale mp dim b le
    (no_ready (b.trans le) (scale.trans le) (fun r => no_design u (design_block r))) W B

end Sketch
end BGT.Gap.Power.Rotations.Closing.Pilot
end
