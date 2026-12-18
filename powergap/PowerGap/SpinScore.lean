/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlaneMotion

/-! An upper bound on one squared increment of a convex function using its supporting vectors at the two endpoints. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable {a b c d r s : ℝ} {x y z w : F}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable {f : F → F} {p : F → ℝ} {u v : ℝ}

def spinScore (f : F → F) (v : ℝ) (z : F × F) : ℝ :=
  2*v^4*‖z.1‖^2 + 2*v^2*⟪f z.1,z.2⟫^2

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spinScore_pos (f : F → F) (v : ℝ) (z : F × F) : 0 ≤ spinScore f v z := by
  unfold spinScore
  positivity

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spinScore_neg (f : F → F) (v : ℝ) (z : F × F) :
    spinScore f (-v) z = spinScore f v z := by unfold spinScore; ring

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spinScore_plane (b : ∀ g, ‖f g‖ ≤ 1) (v : ℝ) (z : F × F) :
    ⟪f z.1,cos v • z.1 + sin v • z.2 - z.1⟫^2 ≤ spinScore f v z := by
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have y : |⟪f z.1,z.1⟫| ≤ ‖z.1‖ := by rw [real_inner_comm]; exact inner_estimate _ (b _)
  have l : ((1-cos v)*⟪f z.1,z.1⟫)^2 ≤ v^4*‖z.1‖^2 := by
    rw [← sq_abs,abs_mul,abs_of_nonneg (spin_cos v).1]
    refine (pow_le_pow_left₀ (mul_nonneg (spin_cos v).1 (abs_nonneg _))
      (mul_le_mul (spin_cos v).2 y (abs_nonneg _) (sq_nonneg _)) _).trans_eq ?_
    ring
  have s := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs : |sin v| ≤ |v|) 2
  rw [sq_abs,sq_abs] at s
  unfold spinScore
  linarith only [l,mul_le_mul_of_nonneg_right s (sq_nonneg ⟪f z.1,z.2⟫),
    sq_nonneg ((1-cos v)*⟪f z.1,z.1⟫+sin v*⟪f z.1,z.2⟫)]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spinScore_upper (b : ∀ g, ‖f g‖ ≤ 1)
    (h : ∀ g k, ⟪f g,k-g⟫ ≤ p k-p g) (u v : ℝ) (z : F × F)
    (e : p (spinPair (u+v) z).1 ≤ p (spinPair u z).1) :
    (p (spinPair u z).1-p (spinPair (u+v) z).1)^2 ≤ spinScore f v (spinPair u z) := by
  have l := h (spinPair u z).1 (spinPair (u+v) z).1
  refine (pow_le_pow_left₀ (sub_nonneg.mpr e)
    (show _ ≤ -⟪f (spinPair u z).1,(spinPair (u+v) z).1-(spinPair u z).1⟫
      by linarith only [l]) 2).trans ?_
  rw [neg_sq,spin_add]
  exact spinScore_plane b v _

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spinScore_both (b : ∀ g, ‖f g‖ ≤ 1)
    (h : ∀ g k, ⟪f g,k-g⟫ ≤ p k-p g) (u v : ℝ) (z : F × F) :
    (p (spinPair u z).1-p (spinPair (u+v) z).1)^2 ≤
      spinScore f v (spinPair u z) + spinScore f v (spinPair (u+v) z) := by
  rcases le_total (p (spinPair (u+v) z).1) (p (spinPair u z).1) with e|e
  · exact (spinScore_upper b h _ _ _ e).trans (le_add_of_nonneg_right (spinScore_pos _ _ _))
  · have l := spinScore_upper b h (u+v) (-v) z (by rwa [add_neg_cancel_right])
    rw [spinScore_neg,add_neg_cancel_right,sub_sq_comm] at l
    exact l.trans (le_add_of_nonneg_left (spinScore_pos _ _ _))

end Sketch
end BGT.Gap.Power.Rotations
