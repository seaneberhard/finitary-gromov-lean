/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProtectedSpread
public import PowerGap.SlotRank

/-! The return estimate needs one power of the number of allowed slots, even after the rank cut. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable {j k : I} {P : Submodule ℝ E} {M N : E ⊗[ℝ] E}

set_option exponentiation.threshold 25000000

theorem assembly_protected {t : ℕ} (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (big : 6000001 ≤ t) (dim : t^1619996 ≤ finrank ℝ E)
    (size : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ (power t 920)^2) :
    StableSpread (inserts b c J K) (power t 920) (t^(splitSize t (finrank ℝ E))) := by
  refine ⟨assembly_energy_spread b c jk pos small (power_pos big _) size,?_⟩
  intro P rank H h
  have sqr : (power t 920)^2 = power t 1840 := by rw [sq,power_mul]
  have u : (Fintype.card (I × UnitIndex J K):ℝ) ≤ power t (splitSize t (finrank ℝ E)) := by
    rw [sqr] at size
    linarith only [size,power_mono big (by have := splitSize_lo t (finrank ℝ E); omega : 1840 ≤ (splitSize t (finrank ℝ E))),
      Nat.cast_nonneg (α := ℝ) (Fintype.card (I × UnitIndex J K))]
  have rp : (finrank ℝ P:ℝ) ≤ power t (splitSize t (finrank ℝ E)) := Nat.cast_le.mpr rank
  have room : 4000*power t 1840*power t (splitSize t (finrank ℝ E)) ≤ (finrank ℝ E:ℝ) := by
    rw [mul_assoc,power_mul]
    exact (power_gain big (by omega : 1840+(splitSize t (finrank ℝ E)) < (splitSize t (finrank ℝ E))+2047) (by norm_num)).trans
      (Nat.cast_le.mpr (split_power big dim le_rfl))
  have cap : (finrank ℝ E:ℝ)*‖firstOp P.starProjection H‖^2 ≤
      (5*power t (splitSize t (finrank ℝ E)))*(2*‖H‖^2) :=
    (insertion_rank b c jk pos small P H h).trans
      (mul_le_mul_of_nonneg_right (by linarith only [rp,u]) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sqr]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (finrank ℝ E:ℝ) by positivity)
  linarith only [mul_le_mul_of_nonneg_right room (sq_nonneg ‖H‖),
    mul_le_mul_of_nonneg_left cap (power_pos big 1840).le]

end Sketch
end BGT.Gap.Power.Rotations
