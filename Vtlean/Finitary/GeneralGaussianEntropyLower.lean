import Vtlean.Finitary.GeneralGaussianEntropy
import Mathlib.Analysis.Convex.Integral

/-! # The Gaussian entropy lower bound for bounded general centre laws -/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Kernel entropy is centre-integrable even without a centre moment bound. -/
theorem integrable_coordinateGaussianKernel_mul_log_center (μ : Measure Ω) [IsFiniteMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (x : ι → ℝ) :
    Integrable (fun a => coordinateGaussianDensity (u a) x *
      Real.log (coordinateGaussianDensity (u a) x)) μ := by
  let c := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) c)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  refine (integrable_const C).mono'
    (Real.continuous_mul_log.measurable.comp
      (continuous_coordinateGaussianKernel.measurable.comp
        (hu.prodMk measurable_const))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => ?_)
  exact hC _ ⟨(coordinateGaussianDensity_pos _ _).le, coordinateGaussianDensity_le_ceiling _ _⟩

/-- Jensen bounds each smoothed entropy integrand by the mean conditional integrand. -/
theorem generalGaussianDensity_mul_log_le_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (x : ι → ℝ) :
    generalGaussianDensity μ u x * Real.log (generalGaussianDensity μ u x) ≤
      ∫ a, coordinateGaussianDensity (u a) x * Real.log (coordinateGaussianDensity (u a) x) ∂μ := by
  exact Real.convexOn_mul_log.map_integral_le Real.continuous_mul_log.continuousOn
    isClosed_Ici (Filter.Eventually.of_forall fun a => (coordinateGaussianDensity_pos (u a) x).le)
    (integrable_coordinateGaussianKernel_center μ u hu x)
    (integrable_coordinateGaussianKernel_mul_log_center μ u hu x)

/-- Bounded centres give a quadratic bound on each conditional log kernel. -/
theorem abs_log_coordinateGaussianDensity_le_radius (u x : ι → ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ j, u j ^ 2 ≤ M) :
    |Real.log (coordinateGaussianDensity u x)| ≤
      (Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi))⁻¹| +
      (Fintype.card ι : ℝ) * M +
      |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)| + ∑ j, x j ^ 2 := by
  have hlo := log_coordinateGaussianDensity_ge_radius u x M hM
  have hhi := Real.log_le_log (coordinateGaussianDensity_pos u x) (coordinateGaussianDensity_le_ceiling u x)
  apply abs_le.mpr
  constructor
  · linarith [abs_nonneg (Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι))]
  · have hp : 0 ≤ (Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi))⁻¹| +
        (Fintype.card ι : ℝ) * M + ∑ j, x j ^ 2 := by positivity
    linarith [le_abs_self (Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι))]

/-- Conditional entropy is jointly integrable, so its spatial and centre integrals can be swapped. -/
theorem integrable_coordinateGaussianKernel_mul_log_prod (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    Integrable (fun z : Ω × (ι → ℝ) => coordinateGaussianDensity (u z.1) z.2 *
      Real.log (coordinateGaussianDensity (u z.1) z.2)) (μ.prod volume) := by
  let C := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (M / 2)) ^ Fintype.card ι
  let K := (Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi))⁻¹| +
    (Fintype.card ι : ℝ) * M +
    |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : ∀ᵐ z : Ω × (ι → ℝ) ∂μ.prod volume, ∀ j, u z.1 j ^ 2 ≤ M := by
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
    exact hM.mono fun a ha => Filter.Eventually.of_forall fun _ => ha
  refine (((integrable_gaussianWideEnvelope_radius K).const_mul C).comp_snd μ).mono'
    (Real.continuous_mul_log.measurable.comp
      (continuous_coordinateGaussianKernel.measurable.comp
        ((hu.comp measurable_fst).prodMk measurable_snd))).aestronglyMeasurable ?_
  filter_upwards [hb] with z hz
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (coordinateGaussianDensity_pos _ _), Real.norm_eq_abs]
  have hd := coordinateGaussianDensity_le_wideEnvelope (u z.1) z.2 M hz
  have hl := abs_log_coordinateGaussianDensity_le_radius (u z.1) z.2 M hM0 hz
  change _ ≤ C * (gaussianWideEnvelope z.2 * (K + ∑ j, z.2 j ^ 2))
  calc
    _ ≤ (C * gaussianWideEnvelope z.2) * (K + ∑ j, z.2 j ^ 2) :=
      mul_le_mul hd hl (abs_nonneg _) (mul_nonneg hC (gaussianWideEnvelope_pos z.2).le)
    _ = _ := by ring

/-- General bounded Gaussian smoothing cannot reduce entropy below that of its noise. -/
theorem generalGaussianEntropy_ge_gaussian (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    (Fintype.card ι : ℝ) * (1 / 2 - Real.log (Real.sqrt (2 * Real.pi))⁻¹) ≤
      generalGaussianEntropy μ u := by
  have hk := integrable_coordinateGaussianKernel_mul_log_prod μ u hu M hM0 hM
  have h := integral_mono (integrable_generalGaussianDensity_mul_log μ u hu M hM0 hM)
    hk.integral_prod_right (generalGaussianDensity_mul_log_le_integral μ u hu)
  rw [← integral_integral_swap hk] at h
  simp_rw [integral_coordinateGaussianDensity_mul_log] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  unfold generalGaussianEntropy
  linarith

/-- The lower bound in the manuscript's explicit dimension and Gaussian-entropy notation. -/
theorem generalGaussianEntropy_ge_gaussian_explicit (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ≤ generalGaussianEntropy μ u := by
  have h := generalGaussianEntropy_ge_gaussian μ u hu M hM0 hM
  rw [Real.log_inv, Real.log_sqrt (by positivity)] at h
  convert h using 1
  ring

end Vtlean.Finitary
