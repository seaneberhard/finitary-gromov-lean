/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AbelianCorner

/-! The polar correction has quadratic size, even though the off-diagonal error is linear. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

omit [DecidableEq (Rot E)]
open Submodule
variable {P : Submodule ℝ E} {τ ρ g : ℝ}

theorem SmallCross.polar_part (h : SmallCross P U τ) (p : 0 ≤ τ) (small : τ < 1) :
    ∃ V : Rot P, ‖op V-cornerMap P P U‖ ≤ τ^2 := by
  have w : τ^2 < 1 := by nlinarith only [p,small]
  refine polar _ (sq_nonneg _) w (corner_bound _ _ _) ?_
  intro v
  have e := norm_sq_eq_add_norm_sq_starProjection (U v) P
  rw [U.norm_map,norm_coe,starProjection_orthogonal_val] at e
  have y := pow_le_pow_left₀ (norm_nonneg _) (h.part v) 2
  rw [mul_pow] at y
  change (1-τ^2)*‖v‖ ≤ ‖P.starProjection (U v)‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  have c : (1-τ^2)^2 ≤ 1-τ^2 := by nlinarith only [w,sq_nonneg τ]
  linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg ‖v‖),e,y]

theorem SmallCross.follows {Y : Rot P} (h : SmallCross P U τ) (p : 0 ≤ τ) (small : τ < 1)
    (near : ‖op Y-cornerMap P P U‖ ≤ τ^2) (v : P) :
    ‖U v-(Y v:E)‖ ≤ 2*τ*‖v‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.starProjection (U v)) _).trans ?_
  rw [two_mul,add_mul]
  refine add_le_add (h.part v) ?_
  rw [norm_sub_rev]
  exact ((op Y-cornerMap P P U).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (near.trans (by nlinarith only [p,small])) (norm_nonneg _))

end Sketch
end BGT.Gap.Power.Rotations
