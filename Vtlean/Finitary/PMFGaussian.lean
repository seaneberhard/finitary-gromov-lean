import Vtlean.Finitary.GaussianCover
import Vtlean.PMFLemmas

/-! # Gaussian smoothing of finite-support probability laws

The mixture weights are the actual PMF masses, indexed by its finite support.
The density is exactly the expectation of the translated Gaussian density.
-/

namespace Vtlean.Finitary

open MeasureTheory
open scoped BigOperators

variable {α ι Κ : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype ι] [Fintype Κ]

theorem finitePMF_support_weights_sum (p : PMF α) (hp : p.support.Finite) :
    ∑ a : hp.toFinset, (p a.val).toReal = 1 := by
  classical
  have h := PMF.integral_eq_sum_of_support_subset (p := p) (s := hp.toFinset)
    (by simp) (fun _ : α => (1 : ℝ))
  rw [Finset.sum_coe_sort hp.toFinset (fun a => (p a).toReal)]
  simpa using h.symm

/-- Gaussian smoothing of a coordinate-valued observable of an actual finite PMF. -/
noncomputable def finitePMFGaussianDensity (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) : (ι → ℝ) → ℝ :=
  gaussianMixtureDensity (fun a : hp.toFinset => (p a.val).toReal) (fun a => u a.val)

noncomputable def finitePMFGaussianEntropy (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) : ℝ :=
  gaussianMixtureEntropy (fun a : hp.toFinset => (p a.val).toReal) (fun a => u a.val)

noncomputable def finitePMFGaussianMeasure (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) : Measure (ι → ℝ) :=
  gaussianMixtureMeasure (fun a : hp.toFinset => (p a.val).toReal) (fun a => u a.val)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem finitePMFGaussianDensity_eq_sum (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) (x : ι → ℝ) :
    finitePMFGaussianDensity p hp u x = ∑ a ∈ hp.toFinset, (p a).toReal * coordinateGaussianDensity (u a) x := by
  classical
  exact Finset.sum_coe_sort hp.toFinset (fun a => (p a).toReal * coordinateGaussianDensity (u a) x)

theorem finitePMFGaussianDensity_eq_integral (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) (x : ι → ℝ) :
    finitePMFGaussianDensity p hp u x = ∫ a, coordinateGaussianDensity (u a) x ∂p.toMeasure := by
  classical
  rw [PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp)]
  rw [finitePMFGaussianDensity, gaussianMixtureDensity,
    Finset.sum_coe_sort hp.toFinset (fun a => (p a).toReal * coordinateGaussianDensity (u a) x)]
  simp only [smul_eq_mul]

theorem finitePMFGaussianDensity_pos (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) (x : ι → ℝ) : 0 < finitePMFGaussianDensity p hp u x :=
  gaussianMixtureDensity_pos _ _ (fun _ => ENNReal.toReal_nonneg) (finitePMF_support_weights_sum p hp) x

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem integrable_finitePMFGaussianDensity (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) : Integrable (finitePMFGaussianDensity p hp u) :=
  integrable_gaussianMixtureDensity _ _

theorem integral_finitePMFGaussianDensity (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) : ∫ x, finitePMFGaussianDensity p hp u x = 1 := by
  rw [finitePMFGaussianDensity, integral_gaussianMixtureDensity, finitePMF_support_weights_sum]

theorem isProbabilityMeasure_finitePMFGaussianMeasure (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) : IsProbabilityMeasure (finitePMFGaussianMeasure p hp u) :=
  isProbabilityMeasure_gaussianMixtureMeasure _ _ (fun _ => ENNReal.toReal_nonneg)
    (finitePMF_support_weights_sum p hp)

theorem integrable_finitePMFGaussianDensity_mul_log (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) :
    Integrable (fun x => finitePMFGaussianDensity p hp u x * Real.log (finitePMFGaussianDensity p hp u x)) :=
  integrable_gaussianMixtureDensity_mul_log _ _ (fun _ => ENNReal.toReal_nonneg)
    (finitePMF_support_weights_sum p hp)

/-- A cover is needed only on the genuine support of the law. -/
theorem finitePMFGaussianEntropy_of_cover [Nonempty Κ] (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) (v : Κ → ι → ℝ) (r : ℝ)
    (hcover : ∀ a ∈ p.support, ∃ b, ∑ j, (u a j - v b j) ^ 2 ≤ r ^ 2) :
    0 ≤ finitePMFGaussianEntropy p hp u - (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ∧
    finitePMFGaussianEntropy p hp u - (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ≤
      Real.log (Fintype.card Κ) + r ^ 2 / 2 := by
  apply gaussianMixtureEntropy_of_cover _ _ (fun _ => ENNReal.toReal_nonneg)
    (finitePMF_support_weights_sum p hp) v r
  intro a
  exact hcover a.val (hp.mem_toFinset.mp a.property)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem finitePMFGaussianEntropy_eq_integral (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) : finitePMFGaussianEntropy p hp u =
      -(∫ x, finitePMFGaussianDensity p hp u x * Real.log (finitePMFGaussianDensity p hp u x)) := rfl

/-- Equal observable laws give equal densities, regardless of the sample indexing. -/
theorem finitePMFGaussianDensity_map {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (hp : p.support.Finite) (f : α → β) (hf : Measurable f)
    (hpmap : (p.map f).support.Finite) (v : β → ι → ℝ) (x : ι → ℝ) :
    finitePMFGaussianDensity (p.map f) hpmap v x = finitePMFGaussianDensity p hp (v ∘ f) x := by
  rw [finitePMFGaussianDensity_eq_integral, finitePMFGaussianDensity_eq_integral]
  have hg := (PMF.integrable_of_finite_support hpmap
    (fun b => coordinateGaussianDensity (v b) x)).aestronglyMeasurable
  rw [← PMF.toMeasure_map f p hf] at hg ⊢
  exact integral_map hf.aemeasurable hg

theorem finitePMFGaussianEntropy_map {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (hp : p.support.Finite) (f : α → β) (hf : Measurable f)
    (hpmap : (p.map f).support.Finite) (v : β → ι → ℝ) :
    finitePMFGaussianEntropy (p.map f) hpmap v = finitePMFGaussianEntropy p hp (v ∘ f) := by
  simp_rw [finitePMFGaussianEntropy_eq_integral, finitePMFGaussianDensity_map p hp f hf hpmap v]

/-- An integral tower formula for the actual PMF Gaussian density. -/
theorem integral_finitePMFGaussianDensity_mul (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) (f : (ι → ℝ) → ℝ)
    (hf : ∀ a ∈ p.support, Integrable (fun x => coordinateGaussianDensity (u a) x * f x)) :
    ∫ x, finitePMFGaussianDensity p hp u x * f x =
      ∫ a, (∫ x, coordinateGaussianDensity (u a) x * f x) ∂p.toMeasure := by
  classical
  rw [PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp)]
  simp_rw [finitePMFGaussianDensity_eq_sum, Finset.sum_mul, mul_assoc, smul_eq_mul]
  rw [integral_finsetSum _ (fun a ha => (hf a (hp.mem_toFinset.mp ha)).const_mul (p a).toReal)]
  simp only [integral_const_mul]

/-- The integral tower identity for the normalized smoothed probability measure. -/
theorem integral_finitePMFGaussianMeasure (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) (f : (ι → ℝ) → ℝ)
    (hf : ∀ a ∈ p.support, Integrable (fun x => coordinateGaussianDensity (u a) x * f x)) :
    ∫ x, f x ∂finitePMFGaussianMeasure p hp u =
      ∫ a, (∫ x, coordinateGaussianDensity (u a) x * f x) ∂p.toMeasure := by
  rw [finitePMFGaussianMeasure, integral_gaussianMixtureMeasure _ _
    (fun _ => ENNReal.toReal_nonneg) (finitePMF_support_weights_sum p hp)]
  exact integral_finitePMFGaussianDensity_mul p hp u f hf

end Vtlean.Finitary
