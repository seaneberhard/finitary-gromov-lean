/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AdaptiveOrder
public import PowerGap.SafeInserts

/-! At the adaptive order the entire insertion space is still spread after a rank cut. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable {j k : I} {P : Submodule ℝ E} {M N : E ⊗[ℝ] E}

set_option exponentiation.threshold 1200000

theorem assembly_wide {t : ℕ} (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (big : 600001 ≤ t) (dim : t^218898 ≤ finrank ℝ E)
    (size : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ (power t (spreadDegree t (finrank ℝ E)))^2) :
    StableSpread (inserts b c J K) (power t (spreadDegree t (finrank ℝ E))) (t^190650) := by
  refine ⟨assembly_energy_spread b c jk pos small (power_pos big _) size,?_⟩
  intro P rank H h
  have sqr : (power t (spreadDegree t (finrank ℝ E)))^2 = power t (powerLength t (finrank ℝ E)+40) := spread_degree_sq _ _
  have u : (Fintype.card (I × UnitIndex J K):ℝ) ≤ power t 190650 := by
    rw [sqr] at size
    linarith only [size,power_mono big (by have := powerLength_hi t (finrank ℝ E); omega : powerLength t (finrank ℝ E)+40 ≤ 190650),
      Nat.cast_nonneg (α := ℝ) (Fintype.card (I × UnitIndex J K))]
  have rp : (finrank ℝ P:ℝ) ≤ power t 190650 := Nat.cast_le.mpr rank
  have room : 4000*power t (powerLength t (finrank ℝ E)+40)*power t 190650 ≤ (finrank ℝ E:ℝ) :=
    spread_cost big dim
  have cap : (finrank ℝ E:ℝ)*‖firstOp P.starProjection H‖^2 ≤
      (5*power t 190650)*(2*‖H‖^2) :=
    (insertion_rank b c jk pos small P H h).trans
      (mul_le_mul_of_nonneg_right (by linarith only [rp,u]) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sqr]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (finrank ℝ E:ℝ) by positivity)
  linarith only [mul_le_mul_of_nonneg_right room (sq_nonneg ‖H‖),
    mul_le_mul_of_nonneg_left cap (power_pos big (powerLength t (finrank ℝ E)+40)).le]

end Sketch
end BGT.Gap.Power.Rotations
