/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GaussianDeviation

/-! The average change of a Lipschitz function under independent Gaussian noise is quadratic in the amplitude. No derivative estimates enter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

variable {p : F → ℝ}

theorem scale_int (move : ∀ g h, |p g-p h| ≤ ‖g-h‖) (c : Continuous p) (r : ℝ) :
    Integrable (fun g => p (r • g)) (stdGaussian F) := by
  refine ((gaussNorm.const_mul |r|).add (integrable_const |p 0|)).mono'
    (by fun_prop) (.of_forall fun g => ?_)
  have h := move (r • g) 0
  rw [sub_zero,norm_smul,Real.norm_eq_abs] at h
  rw [Real.norm_eq_abs]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)

theorem add_int (move : ∀ g h, |p g-p h| ≤ ‖g-h‖) (c : Continuous p) (s : ℝ) :
    Integrable (fun g => p (g.1+s • g.2)) (twins F) := by
  have e : (1:ℝ)^2+s^2 = (√(1+s^2))^2 := by rw [one_pow,Real.sq_sqrt (by positivity)]
  simpa only [mixGauss,one_smul] using scaled_int e (by positivity) c (scale_int move c _)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem scale_increase (move : ∀ g h, |p g-p h| ≤ ‖g-h‖) (s : ℝ) (g : F) :
    p (√(1+s^2) • g)-p g ≤ s^2*‖g‖ := by
  have a := move (√(1+s^2) • g) g
  refine ((le_abs_self _).trans a).trans ?_
  rw [show √(1+s^2) • g-g = (√(1+s^2)-1) • g by rw [sub_smul,one_smul],
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr
      (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [sub_le_iff_le_add]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (s^2)]⟩

theorem noise_increase [Nontrivial F] (move : ∀ g h, |p g-p h| ≤ ‖g-h‖)
    (c : Continuous p) (u : Integrable p (stdGaussian F)) (s : ℝ) :
    (∫ g, ∫ h, p (g+s • h) ∂stdGaussian F ∂stdGaussian F) - ∫ g, p g ∂stdGaussian F ≤
      s^2*dR F := by
  have h := add_int move c s
  rw [← integral_prod _ h,add_law s c,← integral_sub (scale_int move c _) u]
  refine (integral_mono (int_sub (scale_int move c _) u) (gaussNorm.const_mul (s^2))
    (scale_increase move s)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left gaussNorm_le (sq_nonneg _)

end Sketch
end BGT.Gap.Power.Rotations
