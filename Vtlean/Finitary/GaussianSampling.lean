import Vtlean.Finitary.GaussianLaw

/-! # Independent Gaussian sampling in finite coordinates -/

namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

/-- Translating independent centred Gaussian coordinates shifts all their means. -/
theorem coordinateGaussianLaw_map_add (u : ι → ℝ) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (fun x => x + u) =
      Measure.pi (fun i => gaussianReal (u i) 1) := by
  have h (i : ι) : AEMeasurable (fun x : ℝ => x + u i) (gaussianReal 0 1) := by
    fun_prop
  change (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
    (fun x i => x i + u i) = _
  rw [Measure.pi_map_pi h]
  simp_rw [gaussianReal_map_add_const, zero_add]

/-- Gaussian expectation can be calculated by adding the mean to centred noise. -/
theorem integral_coordinateGaussianLaw_add (u : ι → ℝ) (f : (ι → ℝ) → ℝ)
    (hf : AEStronglyMeasurable f (Measure.pi (fun i => gaussianReal (u i) 1))) :
    (∫ x, f x ∂Measure.pi (fun i => gaussianReal (u i) 1)) =
      ∫ x, f (x + u) ∂Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  rw [← coordinateGaussianLaw_map_add u] at hf ⊢
  exact integral_map (by fun_prop) hf

/-- The finite-PMF smoothing integral is expectation of a function of independent
PMF sampling and centred Gaussian noise, followed by addition. -/
theorem integral_finitePMFGaussianMeasure_independent
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (hp : p.support.Finite) (u : α → ι → ℝ) (f : (ι → ℝ) → ℝ)
    (hf : Measurable f)
    (hc : ∀ a ∈ p.support, Integrable (fun x => coordinateGaussianDensity (u a) x * f x))
    (hi : Integrable (fun z : α × (ι → ℝ) => f (z.2 + u z.1))
      (p.toMeasure.prod (Measure.pi (fun _ : ι => gaussianReal 0 1)))) :
    (∫ x, f x ∂finitePMFGaussianMeasure p hp u) =
      ∫ z, f (z.2 + u z.1)
        ∂p.toMeasure.prod (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  rw [integral_finitePMFGaussianMeasure_productLaw p hp u f hc, integral_prod _ hi]
  congr 1
  funext a
  exact integral_coordinateGaussianLaw_add (u a) f hf.aestronglyMeasurable

/-- The smoothed PMF measure is exactly the law obtained by independent
sampling and addition of standard Gaussian coordinates. -/
theorem finitePMFGaussianMeasure_eq_map_independent
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (hp : p.support.Finite) (u : α → ι → ℝ) (hu : Measurable u) :
    finitePMFGaussianMeasure p hp u =
      (p.toMeasure.prod (Measure.pi (fun _ : ι => gaussianReal 0 1))).map
        (fun z => z.2 + u z.1) := by
  classical
  let μ := p.toMeasure.prod (Measure.pi (fun _ : ι => gaussianReal 0 1))
  let T : α × (ι → ℝ) → (ι → ℝ) := fun z => z.2 + u z.1
  have hT : Measurable T := measurable_snd.add (hu.comp measurable_fst)
  let := isProbabilityMeasure_finitePMFGaussianMeasure p hp u
  have : IsProbabilityMeasure (μ.map T) := Measure.isProbabilityMeasure_map hT.aemeasurable
  apply Measure.ext
  intro s hs
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  have hc : ∀ a ∈ p.support, Integrable
      (fun x => coordinateGaussianDensity (u a) x * s.indicator (fun _ => (1 : ℝ)) x) := by
    intro a _
    simpa only [← Set.indicator_mul_right, mul_one] using
      (integrable_coordinateGaussianDensity (u a)).indicator hs
  have hi : Integrable (fun z => s.indicator (fun _ => (1 : ℝ)) (T z)) μ := by
    convert (integrable_const (1 : ℝ) : Integrable (fun _ => (1 : ℝ)) μ).indicator
      (hs.preimage hT) using 1 <;> try rfl
  have h := integral_finitePMFGaussianMeasure_independent p hp u
    (s.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hs) hc hi
  rw [← integral_map hT.aemeasurable
    (measurable_const.indicator hs).aestronglyMeasurable] at h
  rw [integral_indicator hs, integral_indicator hs, setIntegral_const, setIntegral_const] at h
  simpa only [smul_eq_mul, mul_one, Measure.real] using h

end Vtlean.Finitary
