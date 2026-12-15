import Vtlean.Finitary.GeneralGaussianEntropy

/-! # Cross entropy and Gibbs comparison for general Gaussian centre laws -/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- A quadratic reference-log bound makes conditional cross entropy jointly integrable. -/
theorem integrable_coordinateGaussianKernel_mul_log_reference
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M)
    (g : (ι → ℝ) → ℝ) (hg : Continuous g) (hgp : ∀ x, 0 < g x)
    (H : ℝ) (hH : 0 ≤ H) (hlog : ∀ x, |Real.log (g x)| ≤ H * (1 + ∑ j, x j ^ 2)) :
    Integrable (fun z : Ω × (ι → ℝ) => coordinateGaussianDensity (u z.1) z.2 *
      Real.log (g z.2)) (μ.prod volume) := by
  let C := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (M / 2)) ^ Fintype.card ι
  have hb : ∀ᵐ z : Ω × (ι → ℝ) ∂μ.prod volume, ∀ j, u z.1 j ^ 2 ≤ M := by
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
    exact hM.mono fun a ha => Filter.Eventually.of_forall fun _ => ha
  refine (((integrable_gaussianWideEnvelope_radius (ι := ι) 1).const_mul (C * H)).comp_snd μ).mono'
    (((continuous_coordinateGaussianKernel.measurable.comp
      ((hu.comp measurable_fst).prodMk measurable_snd)).mul
      ((hg.log (fun x => (hgp x).ne')).measurable.comp measurable_snd)).aestronglyMeasurable) ?_
  filter_upwards [hb] with z hz
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (coordinateGaussianDensity_pos _ _), Real.norm_eq_abs]
  have hd := coordinateGaussianDensity_le_wideEnvelope (u z.1) z.2 M hz
  change _ ≤ (C * H) * (gaussianWideEnvelope z.2 * (1 + ∑ j, z.2 j ^ 2))
  calc
    _ ≤ coordinateGaussianDensity (u z.1) z.2 * (H * (1 + ∑ j, z.2 j ^ 2)) :=
      mul_le_mul_of_nonneg_left (hlog z.2) (coordinateGaussianDensity_pos _ _).le
    _ ≤ (C * gaussianWideEnvelope z.2) * (H * (1 + ∑ j, z.2 j ^ 2)) :=
      mul_le_mul_of_nonneg_right hd (mul_nonneg hH (by positivity))
    _ = _ := by ring

/-- The actual general-law density has an integrable cross-entropy integrand. -/
theorem integrable_generalGaussianDensity_mul_log_reference
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M)
    (g : (ι → ℝ) → ℝ) (hg : Continuous g) (hgp : ∀ x, 0 < g x)
    (H : ℝ) (hH : 0 ≤ H) (hlog : ∀ x, |Real.log (g x)| ≤ H * (1 + ∑ j, x j ^ 2)) :
    Integrable (fun x => generalGaussianDensity μ u x * Real.log (g x)) := by
  have h := (integrable_coordinateGaussianKernel_mul_log_reference μ u hu M hM g hg hgp H hH hlog).integral_prod_right
  have heq : (fun x => ∫ a, coordinateGaussianDensity (u a) x * Real.log (g x) ∂μ) =
      fun x => generalGaussianDensity μ u x * Real.log (g x) := by
    funext x
    rw [integral_mul_const]
    rfl
  rwa [heq] at h

/-- Fubini expresses the actual cross entropy as mean conditional cross entropy. -/
theorem integral_generalGaussianDensity_mul_log_reference
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M)
    (g : (ι → ℝ) → ℝ) (hg : Continuous g) (hgp : ∀ x, 0 < g x)
    (H : ℝ) (hH : 0 ≤ H) (hlog : ∀ x, |Real.log (g x)| ≤ H * (1 + ∑ j, x j ^ 2)) :
    (∫ x, generalGaussianDensity μ u x * Real.log (g x)) =
      ∫ a, (∫ x, coordinateGaussianDensity (u a) x * Real.log (g x)) ∂μ := by
  have hk := integrable_coordinateGaussianKernel_mul_log_reference μ u hu M hM g hg hgp H hH hlog
  calc
    _ = ∫ x, ∫ a, coordinateGaussianDensity (u a) x * Real.log (g x) ∂μ := by
      congr 1
      funext x
      exact (integral_mul_const (Real.log (g x)) (fun a => coordinateGaussianDensity (u a) x)).symm
    _ = _ := (integral_integral_swap hk).symm

/-- Gibbs comparison with any positive normalized reference of quadratic log growth. -/
theorem generalGaussianEntropy_le_reference_crossEntropy
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M)
    (g : (ι → ℝ) → ℝ) (hg : Continuous g) (hgp : ∀ x, 0 < g x)
    (hgi : Integrable g) (hgm : ∫ x, g x = 1)
    (H : ℝ) (hH : 0 ≤ H) (hlog : ∀ x, |Real.log (g x)| ≤ H * (1 + ∑ j, x j ^ 2)) :
    generalGaussianEntropy μ u ≤ -(∫ x, generalGaussianDensity μ u x * Real.log (g x)) := by
  have hp (x : ι → ℝ) :
      generalGaussianDensity μ u x * Real.log (g x) -
        generalGaussianDensity μ u x * Real.log (generalGaussianDensity μ u x) ≤
      g x - generalGaussianDensity μ u x := by
    have hf := generalGaussianDensity_pos μ u hu x
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hgp x) hf)) hf.le
    rw [Real.log_div (hgp x).ne' hf.ne'] at h
    have heq : generalGaussianDensity μ u x * (g x / generalGaussianDensity μ u x - 1) =
        g x - generalGaussianDensity μ u x := by field_simp
    rw [heq] at h
    nlinarith
  have hc := integrable_generalGaussianDensity_mul_log_reference μ u hu M hM g hg hgp H hH hlog
  have hf := integrable_generalGaussianDensity_mul_log μ u hu M hM0 hM
  have h := integral_mono (hc.sub hf) (hgi.sub (integrable_generalGaussianDensity μ u hu)) hp
  simp only [Pi.sub_apply] at h
  rw [integral_sub hc hf, integral_sub hgi (integrable_generalGaussianDensity μ u hu),
    hgm, integral_generalGaussianDensity μ u hu] at h
  unfold generalGaussianEntropy
  linarith

end Vtlean.Finitary
