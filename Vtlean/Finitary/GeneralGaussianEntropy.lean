import Vtlean.Finitary.GeneralGaussianLaw
import Vtlean.Finitary.GaussianWideEnvelope

/-! # Entropy finiteness for bounded general Gaussian centre laws

An almost-everywhere squared-coordinate budget gives a common Gaussian tail
and a quadratic logarithmic bound. These prove the entropy integral and the
logarithm's second moment are integrable for the actual smoothing law.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- A squared-centre budget gives a pointwise quadratic lower bound on the kernel's log. -/
theorem log_coordinateGaussianDensity_ge_radius (u x : ι → ℝ) (M : ℝ)
    (hM : ∀ j, u j ^ 2 ≤ M) :
    -((Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi))⁻¹| +
      (Fintype.card ι : ℝ) * M + ∑ j, x j ^ 2) ≤
      Real.log (coordinateGaussianDensity u x) := by
  rw [log_coordinateGaussianDensity]
  have h (j : ι) :
      -(|Real.log (Real.sqrt (2 * Real.pi))⁻¹| + M + x j ^ 2) ≤
        Real.log (Real.sqrt (2 * Real.pi))⁻¹ - (x j - u j) ^ 2 / 2 := by
    nlinarith [neg_abs_le (Real.log (Real.sqrt (2 * Real.pi))⁻¹),
      sq_nonneg (x j + u j), hM j]
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h j)
  simpa only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] using hs

/-- Almost-everywhere bounded centres give a Gaussian lower envelope for the actual density. -/
theorem generalGaussianDensity_ge_exp_radius (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (M : ℝ)
    (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) (x : ι → ℝ) :
    Real.exp (-((Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi))⁻¹| +
      (Fintype.card ι : ℝ) * M + ∑ j, x j ^ 2)) ≤ generalGaussianDensity μ u x := by
  let c := Real.exp (-((Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi))⁻¹| +
    (Fintype.card ι : ℝ) * M + ∑ j, x j ^ 2))
  have hc : ∀ᵐ a ∂μ, c ≤ coordinateGaussianDensity (u a) x := by
    filter_upwards [hM] with a ha
    rw [← Real.exp_log (coordinateGaussianDensity_pos (u a) x)]
    exact Real.exp_le_exp.mpr (log_coordinateGaussianDensity_ge_radius (u a) x M ha)
  have h := integral_mono_ae (integrable_const c)
    (integrable_coordinateGaussianKernel_center μ u hu x) hc
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, c, generalGaussianDensity] using h

/-- The density retains a common wide Gaussian tail under an almost-everywhere budget. -/
theorem generalGaussianDensity_le_wideEnvelope (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (M : ℝ)
    (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) (x : ι → ℝ) :
    generalGaussianDensity μ u x ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (M / 2)) ^ Fintype.card ι *
        gaussianWideEnvelope x := by
  have h := integral_mono_ae (integrable_coordinateGaussianKernel_center μ u hu x)
    (integrable_const _) (hM.mono fun a ha => coordinateGaussianDensity_le_wideEnvelope (u a) x M ha)
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, generalGaussianDensity] using h

/-- A uniform quadratic bound for the logarithm of the actual general-law density. -/
theorem abs_log_generalGaussianDensity_le_radius (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) (x : ι → ℝ) :
    |Real.log (generalGaussianDensity μ u x)| ≤
      (Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi))⁻¹| +
      (Fintype.card ι : ℝ) * M +
      |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)| + ∑ j, x j ^ 2 := by
  have hlo := Real.log_le_log (Real.exp_pos _)
    (generalGaussianDensity_ge_exp_radius μ u hu M hM x)
  rw [Real.log_exp] at hlo
  have hhi := Real.log_le_log (generalGaussianDensity_pos μ u hu x)
    (generalGaussianDensity_le_ceiling μ u hu x)
  apply abs_le.mpr
  constructor
  · linarith [abs_nonneg (Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι))]
  · have hp : 0 ≤ (Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi))⁻¹| +
        (Fintype.card ι : ℝ) * M + ∑ j, x j ^ 2 := by positivity
    linarith [le_abs_self (Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι))]

/-- Affine functions of the squared radius are integrable against the wide envelope. -/
theorem integrable_gaussianWideEnvelope_radius (K : ℝ) :
    Integrable (fun x : ι → ℝ => gaussianWideEnvelope x * (K + ∑ j, x j ^ 2)) := by
  refine ((integrable_gaussianWideEnvelope_radius_product K K).add
    integrable_gaussianWideEnvelope).mono'
    ((continuous_gaussianWideEnvelope.mul (by fun_prop)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (gaussianWideEnvelope_pos x)]
  have h : |K + ∑ j, x j ^ 2| ≤ (K + ∑ j, x j ^ 2) ^ 2 + 1 := by
    nlinarith [sq_nonneg (|K + ∑ j, x j ^ 2| - 1), sq_abs (K + ∑ j, x j ^ 2)]
  have hm := mul_le_mul_of_nonneg_left h (gaussianWideEnvelope_pos x).le
  simpa only [pow_two, mul_add, mul_one, Pi.add_apply, Real.norm_eq_abs] using hm

/-- The entropy integrand is genuinely Lebesgue integrable for bounded general centres. -/
theorem integrable_generalGaussianDensity_mul_log (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    Integrable (fun x => generalGaussianDensity μ u x * Real.log (generalGaussianDensity μ u x)) := by
  let C := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (M / 2)) ^ Fintype.card ι
  let K := (Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi))⁻¹| +
    (Fintype.card ι : ℝ) * M +
    |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc := continuous_generalGaussianDensity μ u hu
  refine ((integrable_gaussianWideEnvelope_radius K).const_mul C).mono'
    ((hc.mul (hc.log (fun x => (generalGaussianDensity_pos μ u hu x).ne'))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (generalGaussianDensity_pos μ u hu x),
    Real.norm_eq_abs]
  have hd := generalGaussianDensity_le_wideEnvelope μ u hu M hM x
  have hl := abs_log_generalGaussianDensity_le_radius μ u hu M hM0 hM x
  change _ ≤ C * (gaussianWideEnvelope x * (K + ∑ j, x j ^ 2))
  calc
    _ ≤ (C * gaussianWideEnvelope x) * (K + ∑ j, x j ^ 2) :=
      mul_le_mul hd hl (abs_nonneg _) (mul_nonneg hC (gaussianWideEnvelope_pos x).le)
    _ = _ := by ring

/-- The log density is integrable under the actual independent-sampling law. -/
theorem integrable_log_generalGaussianDensity (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    Integrable (fun x => Real.log (generalGaussianDensity μ u x)) (generalGaussianMeasure μ u) := by
  rw [generalGaussianMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_generalGaussianDensity μ u hu).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (generalGaussianDensity_pos μ u hu _).le, smul_eq_mul]
    using integrable_generalGaussianDensity_mul_log μ u hu M hM0 hM

/-- The squared log density is also Lebesgue integrable after weighting by the density. -/
theorem integrable_generalGaussianDensity_mul_log_sq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    Integrable (fun x => generalGaussianDensity μ u x *
      Real.log (generalGaussianDensity μ u x) ^ 2) := by
  let C := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (M / 2)) ^ Fintype.card ι
  let K := (Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi))⁻¹| +
    (Fintype.card ι : ℝ) * M +
    |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc := continuous_generalGaussianDensity μ u hu
  refine ((integrable_gaussianWideEnvelope_radius_product K K).const_mul C).mono'
    ((hc.mul ((hc.log (fun x => (generalGaussianDensity_pos μ u hu x).ne')).pow 2)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (generalGaussianDensity_pos μ u hu x).le (sq_nonneg _))]
  have hd := generalGaussianDensity_le_wideEnvelope μ u hu M hM x
  have hl := pow_le_pow_left₀ (abs_nonneg _) (abs_log_generalGaussianDensity_le_radius μ u hu M hM0 hM x) 2
  rw [sq_abs] at hl
  change _ ≤ C * (gaussianWideEnvelope x * ((K + ∑ j, x j ^ 2) * (K + ∑ j, x j ^ 2)))
  calc
    _ ≤ (C * gaussianWideEnvelope x) * (K + ∑ j, x j ^ 2) ^ 2 :=
      mul_le_mul hd hl (sq_nonneg _) (mul_nonneg hC (gaussianWideEnvelope_pos x).le)
    _ = _ := by ring

/-- The logarithm belongs to L² of the actual general smoothing measure. -/
theorem memLp_log_generalGaussianDensity (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    MemLp (fun x => Real.log (generalGaussianDensity μ u x)) 2 (generalGaussianMeasure μ u) := by
  apply (memLp_two_iff_integrable_sq
    ((continuous_generalGaussianDensity μ u hu).log
      (fun x => (generalGaussianDensity_pos μ u hu x).ne')).aestronglyMeasurable).2
  rw [generalGaussianMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_generalGaussianDensity μ u hu).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (generalGaussianDensity_pos μ u hu _).le, smul_eq_mul]
    using integrable_generalGaussianDensity_mul_log_sq μ u hu M hM0 hM

/-- Differential entropy of the actual arbitrary-law smoothing density. -/
noncomputable def generalGaussianEntropy (μ : Measure Ω) (u : Ω → ι → ℝ) : ℝ :=
  -(∫ x, generalGaussianDensity μ u x * Real.log (generalGaussianDensity μ u x))

/-- Entropy is negative expectation of the log density under the actual smoothed law. -/
theorem generalGaussianEntropy_eq_neg_integral_log (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) :
    generalGaussianEntropy μ u =
      -(∫ x, Real.log (generalGaussianDensity μ u x) ∂generalGaussianMeasure μ u) := by
  rw [integral_generalGaussianMeasure μ u hu]
  rfl

/-- The general-law entropy agrees exactly with the established finite-PMF entropy. -/
theorem generalGaussianEntropy_finitePMF [MeasurableSingletonClass Ω]
    (p : PMF Ω) (hp : p.support.Finite) (u : Ω → ι → ℝ) :
    generalGaussianEntropy p.toMeasure u = finitePMFGaussianEntropy p hp u := by
  unfold generalGaussianEntropy
  simp_rw [generalGaussianDensity_finitePMF p hp u]
  rfl

end Vtlean.Finitary
