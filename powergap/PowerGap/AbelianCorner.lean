/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TrackedCorner
public import PowerGap.Parts
public import PowerGap.Median

/-! A quadratic error for multiplication inside a nearly invariant summand. -/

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

def SmallCross (P : Submodule ℝ E) (U : Rot E) (τ : ℝ) :=
  ‖P.starProjection * op U - op U * P.starProjection‖ ≤ τ

theorem SmallCross.part (h : SmallCross P U τ) (v : P) :
    ‖U v-P.starProjection (U v)‖ ≤ τ*‖v‖ := by
  have a := ((P.starProjection * op U - op U * P.starProjection).le_opNorm (v:E)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  change ‖P.starProjection (U v)-U (P.starProjection v)‖ ≤ _ at a
  rw [starProjection_eq_self_iff.mpr v.prop,norm_sub_rev,norm_coe] at a
  exact a

theorem SmallCross.other (h : SmallCross P U τ) (y : P.starProjection x = 0) :
    ‖P.starProjection (U x)‖ ≤ τ*‖x‖ := by
  have a := ((P.starProjection * op U - op U * P.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  change ‖P.starProjection (U x)-U (P.starProjection x)‖ ≤ _ at a
  rwa [y,map_zero,sub_zero] at a

theorem SmallCross.flip (h : SmallCross P U τ) : SmallCross Pᗮ U τ := by
  unfold SmallCross
  rw [opposite,norm_sub_rev]
  exact h

theorem SmallCross.corner_mul (h : SmallCross P U τ) (k : SmallCross P V τ) (p : 0 ≤ τ) :
    ‖cornerMap P P (U*V)-cornerMap P P U*cornerMap P P V‖ ≤ τ^2 := by
  refine opNorm_le_bound _ (sq_nonneg _) ?_
  intro v
  let y := V v - P.starProjection (V v)
  have e : P.starProjection y = 0 := by
    unfold y
    rw [map_sub,starProjection_eq_self_iff.mpr
      (P.starProjection_apply_mem (V v)),sub_self]
  have c := (h.other e).trans (mul_le_mul_of_nonneg_left (k.part v) p)
  change ‖P.starProjection (U (V v))-P.starProjection (U (P.starProjection (V v)))‖ ≤ _
  rw [← map_sub,← map_sub,sq,mul_assoc]
  exact c

end Sketch
end BGT.Gap.Power.Rotations
