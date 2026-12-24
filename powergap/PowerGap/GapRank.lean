/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CheapScreen
public import PowerGap.CommonBudget

/-! If no restart is available, the ambient block is already large. This improves the subsequent comparison of scales. -/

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
  {δ ε : ℝ} {L l k t e j m n i a z : ℕ}
  {I : Type} {S : Finset I} {R : I → Rot E} {D : Finset (Rot E)}

set_option exponentiation.threshold 25000000

theorem gap_initial_width (big : 6000001 ≤ t) : (tower t 4)⁻¹ ≤ (weak big).ρ 0 := by
  change (tower t 4)⁻¹ ≤ widthAt (t^300000) 3 0
  refine (inv_anti₀ (by norm_num : (0:ℝ) < 80000) (tower_big big _ (by decide))).trans ?_
  norm_num [widthAt]

variable [Nontrivial E] [Finite I]

theorem SafeFamily.gap_rank [DecidableEq (Rot E)] (p : SafeFamily t D J S R)
    (guard : Common t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : GapAt t e i D J) (fit : i+2 ≤ 311557)
    (many : 2^(finrank ℝ E*t^1512386) < price S R ((weak big).ρ 0)) :
    1512379+(i+i) ≤ e+1 := by
  by_contra! h
  apply many.not_ge
  have lo := scale.lo
  refine Common.thin guard (j := 1512381) big scale s b
    ((inv_anti₀ (tower_pos _ _) (tower_mono big (by decide : 4 ≤ 39))).trans
      (gap_initial_width big)) (by clear * - lo; rw [Rotations.splitAt_eq]; omega) ?_
  intro T sub thin
  have size : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^(min (e+1) 3000001) := by
    rw [finrank_tensorProduct]
    apply Nat.mul_le_mul_left
    rcases min_choice (e+1) 3000001 with h|h
    · rw [h]; exact scale.upto
    rw [h]; exact scale.max
  have g : SafeFamily t D J T R := fun _ x _ y => p _ (sub x) _ (sub y)
  apply g.cheap_count (i := i) big scale s b thin (by omega) (by omega)
    (by decide) (by decide) size (by omega) (by omega) (by omega)
    (fun x => point (R x)) (fun _ _ => point_unit _)
  intro x _ y _
  rw [point,point,frame_pair]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (invPower_pos big _).le)

end Sketch
end BGT.Gap.Power.Rotations
