/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SkewMotion

/-! A quadratic bound for projections of a supporting vector onto a skew rotation of its input. Apply a polar correction in both signs and use the quarter-turn estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {D X : F →L[ℝ] F} {w r ε : ℝ} {g : F}

open ProbabilityTheory MeasureTheory
variable {f : F → F} {p : F → ℝ} {U V : Rot F}

omit [FiniteDimensional ℝ F] in
theorem skew_compare (b : ∀ g, ‖f g‖ ≤ 1) (h : ∀ g k, ⟪f g,k-g⟫ ≤ p k-p g)
    (fix : ∀ g, ‖U g-(g+X g)‖ ≤ 3*ε*‖g‖) (g : F) :
    ⟪f g,X g⟫ ≤ p (U g)-p g+3*ε*‖g‖ := by
  have e := (le_abs_self _).trans (inner_estimate (g+X g-U g) (b g))
  rw [norm_sub_rev,real_inner_comm,inner_sub_right,inner_add_right] at e
  have y := h g (U g)
  rw [inner_sub_right] at y
  linarith only [e,y,fix g]

theorem square_from_sides {a b c d : ℝ} (h : a ≤ b+d) (k : -a ≤ c+d) :
    a^2 ≤ 2*(b^2+c^2+d^2) := by
  rcases le_total 0 a with r|r
  · linarith only [pow_le_pow_left₀ r h 2,sq_nonneg (b-d),sq_nonneg c]
  · linarith only [pow_le_pow_left₀ (neg_nonneg.mpr r) k 2,sq_nonneg (c-d),sq_nonneg b]

variable [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

theorem skew_estimate (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1)
    (d : Continuous p) (h : ∀ g k, ⟪f g,k-g⟫ ≤ p k-p g)
    (sk : adjoint X = -X) (sm : ‖X‖^2 ≤ ε) (q : ε < 1) :
    (∫ g, ⟪f g,X g⟫^2 ∂stdGaussian F) ≤ 1280+18*ε^2*dR F := by
  obtain ⟨U,m⟩ := skew_motion sk sm q
  obtain ⟨V,n⟩ := skew_motion (X := -X) (by rw [map_neg,sk]) (by rwa [norm_neg]) q
  have a := rotation_variance c b d h U
  have e := rotation_variance c b d h V
  have i := (gaussPow (F := F) 2).const_mul ((3*ε)^2)
  have j := int_add a.1 e.1
  have l := (int_add j i).const_mul 2
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    l (.of_forall fun g => ?_)).trans ?_
  · have w := skew_compare b h n g
    rw [neg_apply,inner_neg_right] at w
    simpa only [mul_pow] using square_from_sides (skew_compare b h m g) w
  · rw [integral_const_mul,integral_add j i,integral_add a.1 e.1,integral_const_mul,
      gaussNormSq]
    linarith only [a.2,e.2]

end Sketch
end BGT.Gap.Power.Rotations
