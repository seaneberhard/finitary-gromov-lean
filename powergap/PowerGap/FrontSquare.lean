/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.Cap
public import PowerGap.CornerCost
public import PowerGap.RankPacking
public import PowerGap.FixedScales

/-! A dyadic refinement on each small cell of an orthogonal alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

theorem left_le (Z X Y : Rot E) :
    ‖op (Z*X)-op (Z*Y)‖ ≤ ‖op X-op Y‖ := by
  rw [map_mul,map_mul,← mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_op Z))

theorem left_eq (Z X Y : Rot E) :
    ‖op (Z*X)-op (Z*Y)‖ = ‖op X-op Y‖ := by
  apply le_antisymm (left_le _ _ _)
  simpa only [inv_mul_cancel_left] using left_le Z⁻¹ (Z*X) (Z*Y)

theorem move_left (Z X : Rot E) :
    ‖op (Z⁻¹*X)-1‖ = ‖op X-op Z‖ := by
  have e := left_eq Z⁻¹ X Z
  rwa [inv_mul_cancel,map_one] at e

theorem square_dist (X : Rot E) (a : ‖op X-1‖ ≤ δ) :
    ‖op (X^2)-1‖ ≤ 2*δ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (op X) _).trans ?_
  rw [sq]
  have b := left_le X X 1
  rw [mul_one,map_one] at b
  rw [two_mul]
  exact add_le_add (b.trans a) a

theorem large_square (h : ‖op X-1‖ ≤ 1/4) (g : ‖op Y-1‖ ≤ 1/4) :
    3*‖op X-op Y‖ ≤ 2*‖op (X^2)-op (Y^2)‖ := by
  let D := op X-op Y
  have e : (2:ℝ) • D = op (X^2)-op (Y^2) - ((op X-1)*D+D*(op Y-1)) := by
    rw [two_smul ℝ D,map_pow,map_pow]
    unfold D
    noncomm_ring
  have a := norm_sub_le (op (X^2)-op (Y^2)) ((op X-1)*D+D*(op Y-1))
  rw [← e,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at a
  have b := (norm_mul_le (op X-1) D).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have c := (norm_mul_le D (op Y-1)).trans (mul_le_mul_of_nonneg_left g (norm_nonneg _))
  change 3*‖D‖ ≤ _
  linarith only [a,(norm_add_le _ _).trans (add_le_add b c)]

end Front
end BGT.Gap.Power.Rotations
