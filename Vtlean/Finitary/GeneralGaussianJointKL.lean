import Vtlean.Finitary.GeneralGaussianJointLaw
import Vtlean.Finitary.GeneralGaussianComparison
import Vtlean.Finitary.GeneralGaussianEntropyLower
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # Continuous Gaussian joint information as actual measure KL divergence

The conditional Gaussian density divided by the observation density is the
actual Radon–Nikodym likelihood ratio against the product of the marginals.
Its integrability and entropy-excess integral are proved for bounded centres.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- The actual joint law is absolutely continuous against the product of its
actual marginals, without any centre moment hypothesis. -/
theorem generalGaussianJoint_absolutelyContinuous
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u) :
    generalGaussianJointMeasure μ u ≪ μ.prod (generalGaussianMeasure μ u) := by
  rw [generalGaussianJoint_product_marginals_density μ u hu]
  apply (withDensity_absolutelyContinuous (μ.prod volume) _).trans
  exact withDensity_absolutelyContinuous'
    (((continuous_generalGaussianDensity μ u hu).measurable.comp measurable_snd).ennreal_ofReal.aemeasurable)
    (Filter.Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr
      (generalGaussianDensity_pos μ u hu z.2)).ne')

/-- The log likelihood ratio is exactly the conditional-to-marginal log density. -/
theorem generalGaussianJoint_llr_eq_log_ratio
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u) :
    llr (generalGaussianJointMeasure μ u) (μ.prod (generalGaussianMeasure μ u))
      =ᵐ[generalGaussianJointMeasure μ u]
        fun z => Real.log (coordinateGaussianDensity (u z.1) z.2 / generalGaussianDensity μ u z.2) := by
  let := isProbabilityMeasure_generalGaussianJointMeasure μ u hu
  have hpac : generalGaussianJointMeasure μ u ≪ μ.prod (volume : Measure (ι → ℝ)) :=
    withDensity_absolutelyContinuous _ _
  have hm : Measurable (fun z : Ω × (ι → ℝ) => ENNReal.ofReal (generalGaussianDensity μ u z.2)) :=
    ((continuous_generalGaussianDensity μ u hu).measurable.comp measurable_snd).ennreal_ofReal
  have hright := Measure.rnDeriv_withDensity_right (generalGaussianJointMeasure μ u)
    (μ.prod (volume : Measure (ι → ℝ))) hm.aemeasurable
    (Filter.Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr
      (generalGaussianDensity_pos μ u hu z.2)).ne')
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
  rw [← generalGaussianJoint_product_marginals_density μ u hu] at hright
  have hleft := Measure.rnDeriv_withDensity (μ.prod (volume : Measure (ι → ℝ)))
    (measurable_generalGaussian_joint_kernel u hu).ennreal_ofReal
  filter_upwards [hpac.ae_eq hright, hpac.ae_eq hleft] with z hx hy
  change (generalGaussianJointMeasure μ u).rnDeriv (μ.prod (generalGaussianMeasure μ u)) z = _ at hx
  change (generalGaussianJointMeasure μ u).rnDeriv (μ.prod (volume : Measure (ι → ℝ))) z = _ at hy
  change Real.log ((generalGaussianJointMeasure μ u).rnDeriv
    (μ.prod (generalGaussianMeasure μ u)) z).toReal = _
  rw [hx, hy, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (generalGaussianDensity_pos μ u hu z.2).le,
    ENNReal.toReal_ofReal (coordinateGaussianDensity_pos _ _).le]
  congr 1
  ring

/-- Bounded general centres supply an explicit quadratic reference-log bound. -/
theorem exists_generalGaussianDensity_log_quadratic_bound
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x, |Real.log (generalGaussianDensity μ u x)| ≤ H * (1 + ∑ j, x j ^ 2) := by
  let K := (Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi))⁻¹| +
    (Fintype.card ι : ℝ) * M + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K + 1, by positivity, fun x => ?_⟩
  have h := abs_log_generalGaussianDensity_le_radius μ u hu M hM0 hM x
  change |Real.log (generalGaussianDensity μ u x)| ≤ K + ∑ j, x j ^ 2 at h
  exact h.trans (by nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg (x j))])

/-- The conditional log density is genuinely integrable under the actual joint law. -/
theorem integrable_generalGaussianJoint_log_kernel
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    Integrable (fun z => Real.log (coordinateGaussianDensity (u z.1) z.2))
      (generalGaussianJointMeasure μ u) := by
  rw [generalGaussianJointMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_generalGaussian_joint_kernel u hu).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (coordinateGaussianDensity_pos _ _).le, smul_eq_mul]
    using integrable_coordinateGaussianKernel_mul_log_prod μ u hu M hM0 hM

/-- The marginal log density is also genuinely integrable under the actual joint law. -/
theorem integrable_generalGaussianJoint_log_density
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    Integrable (fun z => Real.log (generalGaussianDensity μ u z.2))
      (generalGaussianJointMeasure μ u) := by
  obtain ⟨H, hH, hlog⟩ := exists_generalGaussianDensity_log_quadratic_bound μ u hu M hM0 hM
  rw [generalGaussianJointMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_generalGaussian_joint_kernel u hu).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (coordinateGaussianDensity_pos _ _).le, smul_eq_mul]
    using integrable_coordinateGaussianKernel_mul_log_reference μ u hu M hM
      (generalGaussianDensity μ u) (continuous_generalGaussianDensity μ u hu)
      (generalGaussianDensity_pos μ u hu) H hH hlog

/-- The actual joint log likelihood ratio is integrable, so no infinite-KL
or undefined-integral convention is used in its entropy identity. -/
theorem integrable_generalGaussianJoint_llr
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    Integrable (llr (generalGaussianJointMeasure μ u) (μ.prod (generalGaussianMeasure μ u)))
      (generalGaussianJointMeasure μ u) := by
  have h := (integrable_generalGaussianJoint_log_kernel μ u hu M hM0 hM).sub
    (integrable_generalGaussianJoint_log_density μ u hu M hM0 hM)
  apply h.congr
  filter_upwards [generalGaussianJoint_llr_eq_log_ratio μ u hu] with z hz
  rw [hz, Real.log_div (coordinateGaussianDensity_pos _ _).ne'
    (generalGaussianDensity_pos μ u hu z.2).ne']
  rfl

/-- Mean conditional log density equals the negative standard Gaussian entropy. -/
theorem integral_generalGaussianJoint_log_kernel
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    (∫ z, Real.log (coordinateGaussianDensity (u z.1) z.2) ∂generalGaussianJointMeasure μ u) =
      -((Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi))) := by
  rw [integral_generalGaussianJointMeasure μ u hu,
    integral_prod _ (integrable_coordinateGaussianKernel_mul_log_prod μ u hu M hM0 hM)]
  simp only [integral_coordinateGaussianDensity_mul_log, integral_const,
    probReal_univ, smul_eq_mul, one_mul]
  rw [Real.log_inv, Real.log_sqrt (by positivity)]
  ring

/-- Mean marginal log density equals the negative actual smoothing entropy. -/
theorem integral_generalGaussianJoint_log_density
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    (∫ z, Real.log (generalGaussianDensity μ u z.2) ∂generalGaussianJointMeasure μ u) =
      -generalGaussianEntropy μ u := by
  obtain ⟨H, hH, hlog⟩ := exists_generalGaussianDensity_log_quadratic_bound μ u hu M hM0 hM
  have hk := integrable_coordinateGaussianKernel_mul_log_reference μ u hu M hM
    (generalGaussianDensity μ u) (continuous_generalGaussianDensity μ u hu)
    (generalGaussianDensity_pos μ u hu) H hH hlog
  rw [integral_generalGaussianJointMeasure μ u hu, integral_prod _ hk,
    ← integral_generalGaussianDensity_mul_log_reference μ u hu M hM
      (generalGaussianDensity μ u) (continuous_generalGaussianDensity μ u hu)
      (generalGaussianDensity_pos μ u hu) H hH hlog]
  simp only [generalGaussianEntropy, neg_neg]

/-- Joint KL divergence against the actual marginal product is finite. -/
theorem generalGaussianJoint_klDiv_ne_top
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    InformationTheory.klDiv (generalGaussianJointMeasure μ u) (μ.prod (generalGaussianMeasure μ u)) ≠ ⊤ :=
  InformationTheory.klDiv_ne_top (generalGaussianJoint_absolutelyContinuous μ u hu)
    (integrable_generalGaussianJoint_llr μ u hu M hM0 hM)

/-- Actual joint continuous information is exactly the Gaussian entropy excess. -/
theorem generalGaussianJoint_klDiv_toReal_eq_entropy_sub
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    (InformationTheory.klDiv (generalGaussianJointMeasure μ u)
      (μ.prod (generalGaussianMeasure μ u))).toReal =
        generalGaussianEntropy μ u - (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) := by
  let := isProbabilityMeasure_generalGaussianJointMeasure μ u hu
  let := isProbabilityMeasure_generalGaussianMeasure μ u hu
  rw [InformationTheory.toReal_klDiv_of_measure_eq
    (generalGaussianJoint_absolutelyContinuous μ u hu) (by simp)]
  have heq : llr (generalGaussianJointMeasure μ u) (μ.prod (generalGaussianMeasure μ u))
      =ᵐ[generalGaussianJointMeasure μ u]
        fun z => Real.log (coordinateGaussianDensity (u z.1) z.2) -
          Real.log (generalGaussianDensity μ u z.2) := by
    filter_upwards [generalGaussianJoint_llr_eq_log_ratio μ u hu] with z hz
    rw [hz, Real.log_div (coordinateGaussianDensity_pos _ _).ne'
      (generalGaussianDensity_pos μ u hu z.2).ne']
  rw [integral_congr_ae heq,
    integral_sub (integrable_generalGaussianJoint_log_kernel μ u hu M hM0 hM)
      (integrable_generalGaussianJoint_log_density μ u hu M hM0 hM),
    integral_generalGaussianJoint_log_kernel μ u hu M hM0 hM,
    integral_generalGaussianJoint_log_density μ u hu M hM0 hM]
  ring

/-- The full extended-real KL identity includes proved finiteness, rather than
only an identity of its real-value projection. -/
theorem generalGaussianJoint_klDiv_eq_entropy_sub
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    InformationTheory.klDiv (generalGaussianJointMeasure μ u) (μ.prod (generalGaussianMeasure μ u)) =
      ENNReal.ofReal (generalGaussianEntropy μ u -
        (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi))) := by
  rw [← generalGaussianJoint_klDiv_toReal_eq_entropy_sub μ u hu M hM0 hM,
    ENNReal.ofReal_toReal (generalGaussianJoint_klDiv_ne_top μ u hu M hM0 hM)]

end Vtlean.Finitary
