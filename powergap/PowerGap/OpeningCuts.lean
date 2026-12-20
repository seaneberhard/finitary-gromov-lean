/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningMass
public import PowerGap.SingularCut
public import PowerGap.EarlyBounds

/-! The adaptive singular value cutoff for the early interval. -/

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

omit [FiniteDimensional ℝ E] in
theorem opening_size (lo : 1002 ≤ v) (hi : v ≤ 550016) (big : 6000001 ≤ t) (h : finrank ℝ E ≤ t^(openDim e)) :
    2*dR E^2 / power t (2*v-316) ≤ (↑(finrank ℝ E*t^(openDim e+317-2*v):ℕ):ℝ)*(1/2)^2 := by
  have low : 1902149 ≤ openDim e := by unfold openDim; omega
  have r : dR E ≤ power t (openDim e) := Nat.cast_le.mpr h
  have w : 8*power t (openDim e) ≤ power t (openDim e+317-2*v)*power t (2*v-316) := by
    rw [power_mul]
    exact power_gain big (by omega) (by norm_num)
  rw [div_le_iff₀ (power_pos big _),Nat.cast_mul]
  change _ ≤ (dR E*power t (openDim e+317-2*v))*(1/2)^2*power t (2*v-316)
  have a := (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 8)).trans w
  linarith only [mul_le_mul_of_nonneg_right a (dR_nonneg E)]

variable [Nontrivial E]

theorem OpeningWord.cut (w : OpeningWord t v J W) (big : 6000001 ≤ t)
    (h : finrank ℝ E ≤ t^(openDim e)) :
    ∃ P : Submodule ℝ (E ⊗[ℝ] E), finrank ℝ P ≤ finrank ℝ E*t^(openDim e+317-2*v) ∧
      ‖adAverage W (balancedLength t v) * Pᗮ.starProjection‖ ≤ 1/2 :=
  small_singular (by norm_num : (0:ℝ) < 1/2)
    ((w.ad_mass big).trans (opening_size w.lo w.hi big h))

end Sketch
end BGT.Gap.Power.Rotations
