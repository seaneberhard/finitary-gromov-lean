import Vtlean.Finitary.GaussianEntropy
import Vtlean.Finitary.GaussianSampling
import Mathlib.MeasureTheory.Integral.Prod

/-! # Gaussian smoothing of arbitrary probability laws

The centre can be any measurable random vector. No finite-support or
boundedness requirement is needed for the density and sampling law.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Joint continuity of the Gaussian kernel in its centre and argument. -/
theorem continuous_coordinateGaussianKernel :
    Continuous (fun z : (ι → ℝ) × (ι → ℝ) => coordinateGaussianDensity z.1 z.2) := by
  unfold coordinateGaussianDensity gaussianPDFReal
  fun_prop

/-- The actual smoothing density, as an expectation over the centre. -/
noncomputable def generalGaussianDensity (μ : Measure Ω) (u : Ω → ι → ℝ)
    (x : ι → ℝ) : ℝ :=
  ∫ a, coordinateGaussianDensity (u a) x ∂μ

/-- The centre integral exists for every point, regardless of its distribution's tails. -/
theorem integrable_coordinateGaussianKernel_center (μ : Measure Ω) [IsFiniteMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (x : ι → ℝ) :
    Integrable (fun a => coordinateGaussianDensity (u a) x) μ := by
  refine (integrable_const ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)).mono'
    (continuous_coordinateGaussianKernel.measurable.comp (hu.prodMk measurable_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (coordinateGaussianDensity_pos _ _)]
  exact coordinateGaussianDensity_le_ceiling _ _

/-- Smoothing has a strictly positive density everywhere. -/
theorem generalGaussianDensity_pos (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (x : ι → ℝ) :
    0 < generalGaussianDensity μ u x := by
  rw [generalGaussianDensity, integral_pos_iff_support_of_nonneg
    (fun a => (coordinateGaussianDensity_pos (u a) x).le)
    (integrable_coordinateGaussianKernel_center μ u hu x)]
  have h : Function.support (fun a => coordinateGaussianDensity (u a) x) = Set.univ := by
    ext a
    simp only [Function.mem_support, (coordinateGaussianDensity_pos (u a) x).ne',
      ne_eq, not_false_eq_true, Set.mem_univ]
  simp [h]

/-- The same Gaussian ceiling bounds the density of every smoothed probability law. -/
theorem generalGaussianDensity_le_ceiling (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (x : ι → ℝ) :
    generalGaussianDensity μ u x ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι := by
  calc
    _ ≤ ∫ _a, (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι ∂μ :=
      integral_mono (integrable_coordinateGaussianKernel_center μ u hu x)
        (integrable_const _) (fun a => coordinateGaussianDensity_le_ceiling (u a) x)
    _ = _ := by simp

/-- Dominated convergence makes the smoothing density continuous. -/
theorem continuous_generalGaussianDensity (μ : Measure Ω) [IsFiniteMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) : Continuous (generalGaussianDensity μ u) := by
  apply continuous_of_dominated
    (bound := fun _ => (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)
  · intro x
    exact (integrable_coordinateGaussianKernel_center μ u hu x).aestronglyMeasurable
  · intro x
    exact Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_pos (coordinateGaussianDensity_pos _ _)]
      exact coordinateGaussianDensity_le_ceiling _ _
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun a => continuous_coordinateGaussianDensity (u a)

/-- The jointly measured kernel is integrable: every conditional density has mass one. -/
theorem integrable_coordinateGaussianKernel_prod (μ : Measure Ω) [IsFiniteMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) :
    Integrable (fun z : Ω × (ι → ℝ) => coordinateGaussianDensity (u z.1) z.2)
      (μ.prod volume) := by
  apply (integrable_prod_iff
    (continuous_coordinateGaussianKernel.measurable.comp
      ((hu.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable).2
  constructor
  · exact Filter.Eventually.of_forall fun a => integrable_coordinateGaussianDensity (u a)
  · have hn : (fun a => ∫ x, ‖coordinateGaussianDensity (u a) x‖) = fun _ => (1 : ℝ) := by
      funext a
      simp_rw [Real.norm_eq_abs, abs_of_pos (coordinateGaussianDensity_pos (u a) _)]
      exact integral_coordinateGaussianDensity (u a)
    change Integrable (fun a => ∫ x, ‖coordinateGaussianDensity (u a) x‖) μ
    rw [hn]
    exact integrable_const _

/-- The density is integrable in the observation variable. -/
theorem integrable_generalGaussianDensity (μ : Measure Ω) [IsFiniteMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) : Integrable (generalGaussianDensity μ u) :=
  (integrable_coordinateGaussianKernel_prod μ u hu).integral_prod_right

/-- The density has total mass one, proved by Fubini rather than assumed. -/
theorem integral_generalGaussianDensity (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) :
    (∫ x, generalGaussianDensity μ u x) = 1 := by
  unfold generalGaussianDensity
  rw [← integral_integral_swap
    (integrable_coordinateGaussianKernel_prod μ u hu)]
  simp_rw [integral_coordinateGaussianDensity]
  simp

/-- The measure defined by the actual smoothing density. -/
noncomputable def generalGaussianMeasure (μ : Measure Ω) (u : Ω → ι → ℝ) :
    Measure (ι → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (generalGaussianDensity μ u x))

/-- The constructed density defines a probability measure. -/
theorem isProbabilityMeasure_generalGaussianMeasure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) :
    IsProbabilityMeasure (generalGaussianMeasure μ u) := by
  constructor
  rw [generalGaussianMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_generalGaussianDensity μ u hu)
      (Filter.Eventually.of_forall fun x => (generalGaussianDensity_pos μ u hu x).le),
    integral_generalGaussianDensity μ u hu, ENNReal.ofReal_one]

/-- Expectations under the constructed law can be calculated using its density. -/
theorem integral_generalGaussianMeasure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (f : (ι → ℝ) → ℝ) :
    (∫ x, f x ∂generalGaussianMeasure μ u) =
      ∫ x, generalGaussianDensity μ u x * f x := by
  rw [generalGaussianMeasure, integral_withDensity_eq_integral_toReal_smul
    (continuous_generalGaussianDensity μ u hu).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (generalGaussianDensity_pos μ u hu _).le, smul_eq_mul]

/-- Bounded measurable tests can be evaluated by independent sampling and addition. -/
theorem integral_generalGaussianMeasure_bounded_independent
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (f : (ι → ℝ) → ℝ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, f x ∂generalGaussianMeasure μ u) =
      ∫ z, f (z.2 + u z.1) ∂μ.prod (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  have hk : Integrable (fun z : Ω × (ι → ℝ) =>
      coordinateGaussianDensity (u z.1) z.2 * f z.2) (μ.prod volume) := by
    refine ((integrable_coordinateGaussianKernel_prod μ u hu).mul_const C).mono'
      (((continuous_coordinateGaussianKernel.measurable.comp
        ((hu.comp measurable_fst).prodMk measurable_snd)).mul
          (hf.comp measurable_snd)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (coordinateGaussianDensity_pos _ _)]
    exact mul_le_mul_of_nonneg_left (hC z.2) (coordinateGaussianDensity_pos _ _).le
  have hi : Integrable (fun z : Ω × (ι → ℝ) => f (z.2 + u z.1))
      (μ.prod (Measure.pi (fun _ : ι => gaussianReal 0 1))) := by
    exact (integrable_const C).mono'
      (hf.comp (measurable_snd.add (hu.comp measurable_fst))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hC (z.2 + u z.1))
  rw [integral_generalGaussianMeasure μ u hu, integral_prod _ hi]
  calc
    (∫ x, generalGaussianDensity μ u x * f x) =
        ∫ x, ∫ a, coordinateGaussianDensity (u a) x * f x ∂μ := by
      congr 1
      funext x
      exact (integral_mul_const (f x) (fun a => coordinateGaussianDensity (u a) x)).symm
    _ = ∫ a, (∫ x, coordinateGaussianDensity (u a) x * f x) ∂μ :=
      (integral_integral_swap hk).symm
    _ = _ := by
      congr 1
      funext a
      rw [← integral_coordinateGaussianLaw]
      exact integral_coordinateGaussianLaw_add (u a) f hf.aestronglyMeasurable

/-- The density measure is exactly the law obtained by adding independent Gaussian noise. -/
theorem generalGaussianMeasure_eq_map_independent (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) :
    generalGaussianMeasure μ u =
      (μ.prod (Measure.pi (fun _ : ι => gaussianReal 0 1))).map
        (fun z => z.2 + u z.1) := by
  let ν := μ.prod (Measure.pi (fun _ : ι => gaussianReal 0 1))
  let T : Ω × (ι → ℝ) → (ι → ℝ) := fun z => z.2 + u z.1
  have hT : Measurable T := measurable_snd.add (hu.comp measurable_fst)
  let := isProbabilityMeasure_generalGaussianMeasure μ u hu
  have : IsProbabilityMeasure (ν.map T) := Measure.isProbabilityMeasure_map hT.aemeasurable
  apply Measure.ext
  intro s hs
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  have h := integral_generalGaussianMeasure_bounded_independent μ u hu
    (s.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hs) 1
    (fun x => by by_cases hx : x ∈ s <;> simp [hx])
  rw [← integral_map hT.aemeasurable
    (measurable_const.indicator hs).aestronglyMeasurable] at h
  rw [integral_indicator hs, integral_indicator hs, setIntegral_const, setIntegral_const] at h
  simpa only [smul_eq_mul, mul_one, Measure.real] using h

/-- Every measurable test is an expectation of the actual independent sampling law. -/
theorem integral_generalGaussianMeasure_independent (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (f : (ι → ℝ) → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂generalGaussianMeasure μ u) =
      ∫ z, f (z.2 + u z.1) ∂μ.prod (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  rw [generalGaussianMeasure_eq_map_independent μ u hu]
  exact integral_map (by fun_prop) hf.aestronglyMeasurable

/-- The general density recovers the previously proved finite-PMF density exactly. -/
theorem generalGaussianDensity_finitePMF [MeasurableSingletonClass Ω]
    (p : PMF Ω) (hp : p.support.Finite) (u : Ω → ι → ℝ) (x : ι → ℝ) :
    generalGaussianDensity p.toMeasure u x = finitePMFGaussianDensity p hp u x :=
  (finitePMFGaussianDensity_eq_integral p hp u x).symm

/-- The general smoothing law extends the existing finite-PMF law. -/
theorem generalGaussianMeasure_finitePMF [MeasurableSingletonClass Ω]
    (p : PMF Ω) (hp : p.support.Finite) (u : Ω → ι → ℝ) :
    generalGaussianMeasure p.toMeasure u = finitePMFGaussianMeasure p hp u := by
  unfold generalGaussianMeasure finitePMFGaussianMeasure gaussianMixtureMeasure
  simp_rw [generalGaussianDensity_finitePMF p hp u]
  rfl

/-- Only the actual law of the centre matters, including for infinitely supported laws. -/
theorem generalGaussianDensity_map {Λ : Type*} [MeasurableSpace Λ]
    (μ : Measure Ω) (v : Ω → Λ) (hv : Measurable v)
    (u : Λ → ι → ℝ) (hu : Measurable u) (x : ι → ℝ) :
    generalGaussianDensity (μ.map v) u x = generalGaussianDensity μ (u ∘ v) x := by
  unfold generalGaussianDensity
  exact integral_map hv.aemeasurable
    (continuous_coordinateGaussianKernel.measurable.comp
      (hu.prodMk measurable_const)).aestronglyMeasurable

/-- Changing the underlying sample space without changing the vector law changes no density. -/
theorem generalGaussianDensity_eq_of_law_eq {Λ : Type*} [MeasurableSpace Λ]
    (μ : Measure Ω) (ν : Measure Λ) (u : Ω → ι → ℝ) (v : Λ → ι → ℝ)
    (hu : Measurable u) (hv : Measurable v) (h : μ.map u = ν.map v) (x : ι → ℝ) :
    generalGaussianDensity μ u x = generalGaussianDensity ν v x := by
  change generalGaussianDensity μ (id ∘ u) x = generalGaussianDensity ν (id ∘ v) x
  rw [← generalGaussianDensity_map μ u hu id measurable_id,
    ← generalGaussianDensity_map ν v hv id measurable_id, h]

end Vtlean.Finitary
