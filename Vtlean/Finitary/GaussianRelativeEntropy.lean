import Vtlean.Finitary.DensitySharpKL
import Vtlean.Finitary.GaussianCover

/-! # Relative entropy and linear tests for finite Gaussian mixtures

Relative entropy is the actual integral of the log density ratio. Gaussian
integrability discharges the density theorem's analytic hypotheses.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω Κ : Type*} [Fintype ι] [Fintype Ω] [Fintype Κ]

noncomputable def gaussianMixtureRelativeEntropy (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) : ℝ :=
  ∫ x, gaussianMixtureDensity w u x *
    Real.log (gaussianMixtureDensity w u x / gaussianMixtureDensity q v x)

theorem integrable_gaussianMixtureDensity_mul_log_ratio
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    Integrable (fun x => gaussianMixtureDensity w u x *
      Real.log (gaussianMixtureDensity w u x / gaussianMixtureDensity q v x)) := by
  have h := (integrable_gaussianMixtureDensity_mul_log w u hw hs).sub
    (integrable_gaussianMixtureDensity_mul_log_mixture w u hw hs q v hq ht)
  apply h.congr
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  simp only [Pi.sub_apply]
  rw [Real.log_div (gaussianMixtureDensity_pos w u hw hs x).ne'
    (gaussianMixtureDensity_pos q v hq ht x).ne']
  ring

theorem gaussianMixtureRelativeEntropy_eq_crossEntropy_sub
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    gaussianMixtureRelativeEntropy w u q v =
      -(∫ x, gaussianMixtureDensity w u x * Real.log (gaussianMixtureDensity q v x)) -
        gaussianMixtureEntropy w u := by
  unfold gaussianMixtureRelativeEntropy gaussianMixtureEntropy
  simp_rw [Real.log_div (gaussianMixtureDensity_pos w u hw hs _).ne'
    (gaussianMixtureDensity_pos q v hq ht _).ne', mul_sub]
  rw [integral_sub (integrable_gaussianMixtureDensity_mul_log w u hw hs)
    (integrable_gaussianMixtureDensity_mul_log_mixture w u hw hs q v hq ht)]
  ring

theorem gaussianMixtureRelativeEntropy_nonneg
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    0 ≤ gaussianMixtureRelativeEntropy w u q v := by
  rw [gaussianMixtureRelativeEntropy_eq_crossEntropy_sub w u hw hs q v hq ht]
  exact sub_nonneg.mpr (gaussianMixtureEntropy_le_mixture_crossEntropy w u hw hs q v hq ht)

/-- Transfer integrability from the actual smoothed law to its density-weighted
Lebesgue integral, for arbitrary real test functions. -/
theorem integrable_gaussianMixtureDensity_mul_of_integrable
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (f : (ι → ℝ) → ℝ) (hf : Integrable f (gaussianMixtureMeasure w u)) :
    Integrable (fun x => gaussianMixtureDensity w u x * f x) := by
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at hf
  simpa only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul] using hf

/-- Sharp KL--Cauchy--Schwarz for the actual Gaussian laws and their genuine
second-moment expectations. -/
theorem gaussianMixtureRelativeEntropy_cauchySchwarz
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1)
    (f : (ι → ℝ) → ℝ) (hfm : Measurable f)
    (hpf : MemLp f 2 (gaussianMixtureMeasure w u))
    (hqf : MemLp f 2 (gaussianMixtureMeasure q v)) :
    ((∫ x, f x ∂gaussianMixtureMeasure w u) - ∫ x, f x ∂gaussianMixtureMeasure q v) ^ 2 ≤
      (2 / 3 : ℝ) * gaussianMixtureRelativeEntropy w u q v *
        (∫ x, f x ^ 2 ∂gaussianMixtureMeasure w u) +
      (4 / 3 : ℝ) * gaussianMixtureRelativeEntropy w u q v *
        (∫ x, f x ^ 2 ∂gaussianMixtureMeasure q v) := by
  have := isProbabilityMeasure_gaussianMixtureMeasure w u hw hs
  have := isProbabilityMeasure_gaussianMixtureMeasure q v hq ht
  simp_rw [integral_gaussianMixtureMeasure w u hw hs, integral_gaussianMixtureMeasure q v hq ht]
  exact sharpKL_density_cauchySchwarz (gaussianMixtureDensity w u) (gaussianMixtureDensity q v) f
    (gaussianMixtureDensity_pos w u hw hs) (gaussianMixtureDensity_pos q v hq ht)
    (continuous_gaussianMixtureDensity w u).measurable
    (continuous_gaussianMixtureDensity q v).measurable hfm
    (integrable_gaussianMixtureDensity w u) (integrable_gaussianMixtureDensity q v)
    (by rw [integral_gaussianMixtureDensity, hs]) (by rw [integral_gaussianMixtureDensity, ht])
    (integrable_gaussianMixtureDensity_mul_log_ratio w u hw hs q v hq ht)
    (integrable_gaussianMixtureDensity_mul_of_integrable w u hw hs f (hpf.integrable (by norm_num)))
    (integrable_gaussianMixtureDensity_mul_of_integrable q v hq ht f (hqf.integrable (by norm_num)))
    (integrable_gaussianMixtureDensity_mul_of_integrable w u hw hs _ hpf.integrable_sq)
    (integrable_gaussianMixtureDensity_mul_of_integrable q v hq ht _ hqf.integrable_sq)

noncomputable def gaussianLinearTest (e c x : ι → ℝ) : ℝ := ∑ j, e j * (x j - c j)

theorem continuous_gaussianLinearTest (e c : ι → ℝ) : Continuous (gaussianLinearTest e c) := by
  unfold gaussianLinearTest
  fun_prop

/-- Every affine linear test has finite second moment under every finite
Gaussian mixture. No moment hypothesis on the test is left as input. -/
theorem memLp_gaussianMixtureMeasure_linearTest
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (e c : ι → ℝ) : MemLp (gaussianLinearTest e c) 2 (gaussianMixtureMeasure w u) := by
  apply memLp_finsetSum
  intro j _
  have h : MemLp (fun x : ι → ℝ => x j - c j) 2 (gaussianMixtureMeasure w u) := by
    apply (memLp_two_iff_integrable_sq
      (((continuous_apply j).sub continuous_const).aestronglyMeasurable)).mpr
    exact integrable_gaussianMixtureMeasure_shifted_sq w u hw hs j (c j)
  exact h.const_mul (e j)

theorem gaussianMixtureRelativeEntropy_linearTest
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1)
    (e c : ι → ℝ) :
    ((∫ x, gaussianLinearTest e c x ∂gaussianMixtureMeasure w u) -
      ∫ x, gaussianLinearTest e c x ∂gaussianMixtureMeasure q v) ^ 2 ≤
      (2 / 3 : ℝ) * gaussianMixtureRelativeEntropy w u q v *
        (∫ x, gaussianLinearTest e c x ^ 2 ∂gaussianMixtureMeasure w u) +
      (4 / 3 : ℝ) * gaussianMixtureRelativeEntropy w u q v *
        (∫ x, gaussianLinearTest e c x ^ 2 ∂gaussianMixtureMeasure q v) :=
  gaussianMixtureRelativeEntropy_cauchySchwarz w u hw hs q v hq ht _
    (continuous_gaussianLinearTest e c).measurable
    (memLp_gaussianMixtureMeasure_linearTest w u hw hs e c)
    (memLp_gaussianMixtureMeasure_linearTest q v hq ht e c)

/-- A common second-moment ceiling gives the exact `2 M` information cost
for the difference in means of any affine linear test. -/
theorem gaussianMixtureRelativeEntropy_linearTest_mean_bound
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1)
    (e c : ι → ℝ) (M : ℝ)
    (hpM : (∫ x, gaussianLinearTest e c x ^ 2 ∂gaussianMixtureMeasure w u) ≤ M)
    (hqM : (∫ x, gaussianLinearTest e c x ^ 2 ∂gaussianMixtureMeasure q v) ≤ M) :
    ((∫ x, gaussianLinearTest e c x ∂gaussianMixtureMeasure w u) -
      ∫ x, gaussianLinearTest e c x ∂gaussianMixtureMeasure q v) ^ 2 ≤
      2 * M * gaussianMixtureRelativeEntropy w u q v := by
  have h := gaussianMixtureRelativeEntropy_linearTest w u hw hs q v hq ht e c
  have hD := gaussianMixtureRelativeEntropy_nonneg w u hw hs q v hq ht
  have hp' := mul_le_mul_of_nonneg_left hpM (show 0 ≤ (2 / 3 : ℝ) * gaussianMixtureRelativeEntropy w u q v by positivity)
  have hq' := mul_le_mul_of_nonneg_left hqM (show 0 ≤ (4 / 3 : ℝ) * gaussianMixtureRelativeEntropy w u q v by positivity)
  nlinarith

end Vtlean.Finitary
