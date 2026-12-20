/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WeightedWord
public import PowerGap.AdAverage
public import PowerGap.BalancedAdjoint

/-! The power average costs an inverse length in the total dimension and a first moment on the prescribed rows. -/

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
  {r s δ ε : ℝ} {L l k t e j m n v : ℕ}

set_option exponentiation.threshold 25000000

variable [Nontrivial E]

theorem OpeningWord.ad_mass (w : OpeningWord t v J W) (big : 6000001 ≤ t) :
    realTr (adjoint (adAverage W (balancedLength t v))*adAverage W (balancedLength t v)) ≤
      2*dR E^2 / power t (2*v-316) := by
  have i := w.lo
  rw [power,Nat.cast_pow]
  exact Spectrum.ad_mass big (by omega) w.squares

end Sketch
end BGT.Gap.Power.Rotations
