/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.QuadraticTranslation

/-! The conditional average of an even, bounded field differs from a polynomial of degree two in the shift by at most the fourth power of the shift length. -/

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
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {x y : F} {H : F → E}

variable {a b r s : ℝ} {G J : F → E}

def gaussMean (H : F → E) := ∫ h, H h ∂stdGaussian F

def scaledField (a : ℝ) (H : F → E) (x : F) := H (a • x)

theorem shift_polynomial (c : Continuous H) (b : ∀ h, ‖H h‖ ≤ 1) (ev : ∀ h, H (-h) = H h)
    (x : F) (v : E) (s : ℝ) :
    |(∫ h, ⟪v,H (h+s • x)⟫ ∂stdGaussian F) -
      (⟪v,gaussMean H⟫+(s^2/2)*⟪v,quadEval e (secondArray e H) x⟫)| ≤
      s^4*(‖x‖^4*‖v‖) := by
  have l (g) : |⟪v,H g⟫| ≤ ‖v‖ :=
    (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (b g))
  have h := even_error (f := fun g => ⟪v,H g⟫) x s (by fun_prop) l (by simp only [ev,implies_true])
  rw [integrated_poly e (.bounded c b) (unit_integrable c.aestronglyMeasurable b)] at h
  exact h

theorem conditional_approx (c : Continuous H) (b : ∀ h, ‖H h‖ ≤ 1) (ev : ∀ h, H (-h) = H h)
    (x : F) (v : E) {a r : ℝ} (p : 0 < a) :
    |(∫ h, ⟪v,H (r • x+a • h)⟫ ∂stdGaussian F) -
      (⟪v,gaussMean (scaledField a H)⟫+
        ((r/a)^2/2)*⟪v,quadEval e (secondArray e (scaledField a H)) x⟫)| ≤
      (r/a)^4*(‖x‖^4*‖v‖) := by
  have d : Continuous (scaledField a H) := by unfold scaledField; fun_prop
  have w (h) : scaledField a H (-h) = scaledField a H h := by
    rw [scaledField,smul_neg,ev,scaledField]
  have u (h) : scaledField a H (h+(r/a) • x) = H (r • x+a • h) := by
    rw [scaledField,smul_add,smul_smul,mul_div_cancel₀ _ p.ne',add_comm]
  simpa only [u] using shift_polynomial e d (fun _ => b _) w x v (r/a)

end Sketch
end BGT.Gap.Power.Rotations
