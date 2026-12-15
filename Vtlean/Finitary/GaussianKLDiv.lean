import Vtlean.Finitary.GaussianRelativeEntropy
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # Gaussian density-ratio entropy is the actual measure KL divergence -/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω Κ : Type*} [Fintype ι] [Fintype Ω] [Fintype Κ]

theorem gaussianMixtureMeasure_absolutelyContinuous
    (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    gaussianMixtureMeasure w u ≪ gaussianMixtureMeasure q v := by
  apply (withDensity_absolutelyContinuous volume _).trans
  exact withDensity_absolutelyContinuous'
    (continuous_gaussianMixtureDensity q v).measurable.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall (fun x => (ENNReal.ofReal_pos.mpr
      (gaussianMixtureDensity_pos q v hq ht x)).ne'))

theorem gaussianMixture_llr_eq_log_ratio
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    llr (gaussianMixtureMeasure w u) (gaussianMixtureMeasure q v) =ᵐ[gaussianMixtureMeasure w u]
      fun x => Real.log (gaussianMixtureDensity w u x / gaussianMixtureDensity q v x) := by
  have := isProbabilityMeasure_gaussianMixtureMeasure w u hw hs
  have hpac : gaussianMixtureMeasure w u ≪ (volume : Measure (ι → ℝ)) :=
    withDensity_absolutelyContinuous volume _
  have hright := Measure.rnDeriv_withDensity_right (gaussianMixtureMeasure w u)
    (volume : Measure (ι → ℝ))
    (continuous_gaussianMixtureDensity q v).measurable.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall (fun x => (ENNReal.ofReal_pos.mpr
      (gaussianMixtureDensity_pos q v hq ht x)).ne'))
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_ne_top))
  have hleft := Measure.rnDeriv_withDensity (volume : Measure (ι → ℝ))
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
  filter_upwards [hpac.ae_eq hright, hpac.ae_eq hleft] with x hx hy
  change (gaussianMixtureMeasure w u).rnDeriv (gaussianMixtureMeasure q v) x = _ at hx
  change (gaussianMixtureMeasure w u).rnDeriv (volume : Measure (ι → ℝ)) x = _ at hy
  change Real.log ((gaussianMixtureMeasure w u).rnDeriv (gaussianMixtureMeasure q v) x).toReal = _
  rw [hx, hy, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (gaussianMixtureDensity_pos q v hq ht x).le,
    ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs x).le]
  congr 1
  ring

theorem integrable_gaussianMixture_log_ratio
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    Integrable (fun x => Real.log (gaussianMixtureDensity w u x / gaussianMixtureDensity q v x))
      (gaussianMixtureMeasure w u) := by
  have h := (integrable_log_gaussianMixtureDensity w u hw hs).sub
    (integrable_log_gaussianMixtureDensity_cross w u hw hs q v hq ht)
  apply h.congr
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  simp only [Pi.sub_apply]
  rw [Real.log_div (gaussianMixtureDensity_pos w u hw hs x).ne'
    (gaussianMixtureDensity_pos q v hq ht x).ne']

theorem integrable_gaussianMixture_llr
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    Integrable (llr (gaussianMixtureMeasure w u) (gaussianMixtureMeasure q v))
      (gaussianMixtureMeasure w u) :=
  (integrable_gaussianMixture_log_ratio w u hw hs q v hq ht).congr
    (gaussianMixture_llr_eq_log_ratio w u hw hs q v hq ht).symm

theorem gaussianMixture_klDiv_ne_top
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    InformationTheory.klDiv (gaussianMixtureMeasure w u) (gaussianMixtureMeasure q v) ≠ ⊤ := by
  have := isProbabilityMeasure_gaussianMixtureMeasure w u hw hs
  have := isProbabilityMeasure_gaussianMixtureMeasure q v hq ht
  exact InformationTheory.klDiv_ne_top (gaussianMixtureMeasure_absolutelyContinuous w u q v hq ht)
    (integrable_gaussianMixture_llr w u hw hs q v hq ht)

/-- The finite real integral is exactly the real value of mathlib's measure
KL divergence; finiteness is proved separately above. -/
theorem gaussianMixtureRelativeEntropy_eq_klDiv_toReal
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    gaussianMixtureRelativeEntropy w u q v =
      (InformationTheory.klDiv (gaussianMixtureMeasure w u) (gaussianMixtureMeasure q v)).toReal := by
  have := isProbabilityMeasure_gaussianMixtureMeasure w u hw hs
  have := isProbabilityMeasure_gaussianMixtureMeasure q v hq ht
  rw [InformationTheory.toReal_klDiv_of_measure_eq
    (gaussianMixtureMeasure_absolutelyContinuous w u q v hq ht) (by simp),
    integral_congr_ae (gaussianMixture_llr_eq_log_ratio w u hw hs q v hq ht),
    integral_gaussianMixtureMeasure w u hw hs]
  rfl

end Vtlean.Finitary
