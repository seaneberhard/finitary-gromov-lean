import Vtlean.Finitary.GeneralGaussianLaw

/-! # The actual joint law of a general sample and its Gaussian observation

The joint density against centre-law times volume is identified with genuine
independent Gaussian sampling. Its two marginals are proved exactly.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Joint measurability of the actual conditional Gaussian density. -/
theorem measurable_generalGaussian_joint_kernel
    (u : Ω → ι → ℝ) (hu : Measurable u) :
    Measurable (fun z : Ω × (ι → ℝ) => coordinateGaussianDensity (u z.1) z.2) := by
  unfold coordinateGaussianDensity gaussianPDFReal
  fun_prop

/-- The joint law of the original sample and its noisy observation. -/
noncomputable def generalGaussianJointMeasure (μ : Measure Ω) (u : Ω → ι → ℝ) :
    Measure (Ω × (ι → ℝ)) :=
  (μ.prod volume).withDensity
    (fun z => ENNReal.ofReal (coordinateGaussianDensity (u z.1) z.2))

/-- Conditional mass one makes the actual joint density a probability law. -/
theorem isProbabilityMeasure_generalGaussianJointMeasure
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u) :
    IsProbabilityMeasure (generalGaussianJointMeasure μ u) := by
  constructor
  rw [generalGaussianJointMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_coordinateGaussianKernel_prod μ u hu)
      (Filter.Eventually.of_forall fun _ => (coordinateGaussianDensity_pos _ _).le),
    integral_prod _ (integrable_coordinateGaussianKernel_prod μ u hu)]
  simp_rw [integral_coordinateGaussianDensity]
  simp

/-- Joint expectations are computed against the actual conditional density. -/
theorem integral_generalGaussianJointMeasure
    (μ : Measure Ω) (u : Ω → ι → ℝ) (hu : Measurable u)
    (f : Ω × (ι → ℝ) → ℝ) :
    (∫ z, f z ∂generalGaussianJointMeasure μ u) =
      ∫ z, coordinateGaussianDensity (u z.1) z.2 * f z ∂μ.prod volume := by
  rw [generalGaussianJointMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_generalGaussian_joint_kernel u hu).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (coordinateGaussianDensity_pos _ _).le, smul_eq_mul]

/-- Bounded joint tests agree with genuine independent Gaussian sampling. -/
theorem integral_generalGaussianJointMeasure_bounded_independent
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (f : Ω × (ι → ℝ) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ z, ‖f z‖ ≤ C) :
    (∫ z, f z ∂generalGaussianJointMeasure μ u) =
      ∫ z, f (z.1, z.2 + u z.1)
        ∂μ.prod (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  have hk : Integrable (fun z : Ω × (ι → ℝ) =>
      coordinateGaussianDensity (u z.1) z.2 * f z) (μ.prod volume) := by
    refine ((integrable_coordinateGaussianKernel_prod μ u hu).mul_const C).mono'
      ((measurable_generalGaussian_joint_kernel u hu).mul hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (coordinateGaussianDensity_pos _ _)]
    exact mul_le_mul_of_nonneg_left (hC z) (coordinateGaussianDensity_pos _ _).le
  have hi : Integrable (fun z : Ω × (ι → ℝ) => f (z.1, z.2 + u z.1))
      (μ.prod (Measure.pi (fun _ : ι => gaussianReal 0 1))) :=
    (integrable_const C).mono'
      (hf.comp (measurable_fst.prodMk (measurable_snd.add (hu.comp measurable_fst)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hC (z.1, z.2 + u z.1))
  rw [integral_generalGaussianJointMeasure μ u hu, integral_prod _ hk, integral_prod _ hi]
  congr 1
  funext a
  change (∫ x, coordinateGaussianDensity (u a) x * f (a, x)) =
    ∫ x, f (a, x + u a) ∂Measure.pi (fun _ : ι => gaussianReal 0 1)
  rw [← integral_coordinateGaussianLaw]
  exact integral_coordinateGaussianLaw_add (u a) (fun x => f (a, x))
    (hf.comp measurable_prodMk_left).aestronglyMeasurable

/-- The density construction is exactly the law of independent noise addition,
with the original sample retained in the first coordinate. -/
theorem generalGaussianJointMeasure_eq_map_independent
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u) :
    generalGaussianJointMeasure μ u =
      (μ.prod (Measure.pi (fun _ : ι => gaussianReal 0 1))).map
        (fun z => (z.1, z.2 + u z.1)) := by
  let ν := μ.prod (Measure.pi (fun _ : ι => gaussianReal 0 1))
  let T : Ω × (ι → ℝ) → Ω × (ι → ℝ) := fun z => (z.1, z.2 + u z.1)
  have hT : Measurable T := measurable_fst.prodMk (measurable_snd.add (hu.comp measurable_fst))
  let := isProbabilityMeasure_generalGaussianJointMeasure μ u hu
  let : IsProbabilityMeasure (ν.map T) := Measure.isProbabilityMeasure_map hT.aemeasurable
  apply Measure.ext
  intro s hs
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  have h := integral_generalGaussianJointMeasure_bounded_independent μ u hu
    (s.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hs) 1
    (fun z => by by_cases hz : z ∈ s <;> simp [hz])
  rw [← integral_map hT.aemeasurable
    (measurable_const.indicator hs).aestronglyMeasurable] at h
  rw [integral_indicator hs, integral_indicator hs, setIntegral_const, setIntegral_const] at h
  simpa only [smul_eq_mul, mul_one, Measure.real] using h

/-- The first marginal is the original probability law. -/
theorem generalGaussianJointMeasure_map_fst
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u) :
    (generalGaussianJointMeasure μ u).map Prod.fst = μ := by
  rw [generalGaussianJointMeasure_eq_map_independent μ u hu,
    Measure.map_map measurable_fst (by fun_prop)]
  change (μ.prod (Measure.pi (fun _ : ι => gaussianReal 0 1))).map Prod.fst = μ
  simp

/-- The second marginal is exactly the previously constructed smoothing law. -/
theorem generalGaussianJointMeasure_map_snd
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u) :
    (generalGaussianJointMeasure μ u).map Prod.snd = generalGaussianMeasure μ u := by
  rw [generalGaussianJointMeasure_eq_map_independent μ u hu,
    Measure.map_map measurable_snd (by fun_prop), generalGaussianMeasure_eq_map_independent μ u hu]
  rfl

/-- The product of the proved marginals has the smoothing density in its
observation coordinate, against the same common reference measure. -/
theorem generalGaussianJoint_product_marginals_density
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u) :
    μ.prod (generalGaussianMeasure μ u) =
      (μ.prod volume).withDensity
        (fun z => ENNReal.ofReal (generalGaussianDensity μ u z.2)) := by
  exact prod_withDensity_right
    (continuous_generalGaussianDensity μ u hu).measurable.ennreal_ofReal

end Vtlean.Finitary
