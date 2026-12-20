/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RayRounded
public import PowerGap.ArcNet

/-! The score changes little when the two twisted products agree only on the translated good columns. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I]
variable {a b c : Finset (Rot E)}

theorem arc_ray_norm (p : a.Nonempty)
    (g : ∀ V ∈ a, ‖(op X - op Z)*op V*Pᗮ.starProjection‖ ≤ ε) :
    ‖(op X - op Z)*rayMean P a‖ ≤ ε := by
  rw [rayMean,rotMean,smul_mul_assoc,Finset.sum_mul,mul_smul_comm,Finset.mul_sum,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  simp only [← mul_assoc]
  have q := sum_le_sum g
  rw [sum_const,nsmul_eq_mul] at q
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans q) (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (by exact_mod_cast p.card_pos.ne') _)

theorem arc_shifted (U : Rot E) (p : ‖(op X - op Z)*B‖ ≤ ε) (k : ‖M‖ ≤ 1) :
    |⟪frame M,frame (shifted B U X)⟫-⟪frame M,frame (shifted B U Z)⟫| ≤ ε := by
  erw [← inner_sub_right (𝕜 := ℝ) (frame M) (frame (shifted B U X)) (frame (shifted B U Z)),
    real_inner_comm]
  refine (inner_estimate _ ((frame_small M).trans k)).trans ?_
  rw [← frame_sub,shifted,shifted,← sub_mul,← sub_mul,frame_right]
  exact (frame_small _).trans p

theorem arc_round (P : Submodule ℝ E) (h : a.Nonempty)
    (z : ‖(op (X*U*Y⁻¹) - op Z)*rayMean P a‖ ≤ ε) :
    rayTest P a U (X,Y) ≤ rayFlatTest P a U Z X + 4*ε := by
  have α := arc_shifted U z (norm_op X)
  change |⟪point X,_⟫ - ⟪point X,_⟫| ≤ ε at α
  rw [shifted_dot] at α
  have β := arc_shifted U z (rayMean_small P h)
  simp only [rayTest,rayFlatTest]
  linarith only [(abs_le.mp β).1,(abs_le.mp α).2]

end Sketch
end BGT.Gap.Power.Rotations
