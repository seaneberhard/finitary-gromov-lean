/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwiceFlat
public import PowerGap.TwiceFee
public import PowerGap.SafeInserts

/-! The two required spread estimates for the insertion space. -/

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

set_option exponentiation.threshold 25000000

theorem assembly_twice {t : ℕ} (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (big : 6000001 ≤ t) (dim : t^1577996 ≤ finrank ℝ E)
    (size : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ (power t (spreadDegree t (finrank ℝ E)))^2) :
    TwiceSpread (inserts b c J K) (power t (spreadDegree t (finrank ℝ E)))
      (power t (halfDegree t (finrank ℝ E))) (t^(splitSize t (finrank ℝ E))) := by
  have room := twice_price big dim
  let m := power t (halfDegree t (finrank ℝ E))
  have p : 100 ≤ m := (by norm_num : (100:ℝ) ≤ 6000001).trans
    (power_big big _ (by unfold halfDegree; omega))
  have q : power t (spreadDegree t (finrank ℝ E)) ≤ m^2 := by
    unfold m
    rw [sq,power_mul]
    apply power_mono big
    unfold spreadDegree halfDegree
    omega
  refine ⟨assembly_energy_spread b c jk pos small (power_pos big _) size,?_,p,
    power_one big _,q,?_⟩
  · intro P rank H h
    have u : (Fintype.card (I × UnitIndex J K):ℝ) ≤ power t (splitSize t (finrank ℝ E)) := by
      rw [spread_degree_sq] at size
      linarith only [size,power_mono big (by have := powerLength_hi t (finrank ℝ E); have := splitSize_lo t (finrank ℝ E); omega :
        powerLength t (finrank ℝ E)+40 ≤ (splitSize t (finrank ℝ E))),
        Nat.cast_nonneg (α := ℝ) (Fintype.card (I × UnitIndex J K))]
    have rp : (finrank ℝ P:ℝ) ≤ power t (splitSize t (finrank ℝ E)) := Nat.cast_le.mpr rank
    have cap : (finrank ℝ E:ℝ)*‖firstOp P.starProjection H‖^2 ≤
        (5*power t (splitSize t (finrank ℝ E)))*(2*‖H‖^2) :=
      (insertion_rank b c jk pos small P H h).trans
        (mul_le_mul_of_nonneg_right (by linarith only [rp,u]) (by positivity))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (finrank ℝ E:ℝ) by positivity)
    linarith only [mul_le_mul_of_nonneg_right room (sq_nonneg ‖H‖),
      mul_le_mul_of_nonneg_left cap (sq_nonneg (power t (halfDegree t (finrank ℝ E))))]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow]
  refine le_trans ?_ room
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (sq_nonneg _)) (Nat.cast_nonneg _)

end Sketch
end BGT.Gap.Power.Rotations
