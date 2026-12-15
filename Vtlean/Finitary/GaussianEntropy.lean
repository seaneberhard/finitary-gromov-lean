import Vtlean.Finitary.GaussianMixture
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

/-! # Finiteness of entropy for finite Gaussian mixtures

A positive component bounds the log density from below by a quadratic.
The Gaussian ceiling bounds it from above. Both bounds are integrable for
the mixture measure, so the entropy integral is genuinely integrable.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- A Gaussian has finite second moments about any fixed coordinate centre. -/
theorem integrable_coordinateGaussianDensity_shifted_sq (u : ι → ℝ) (j : ι) (c : ℝ) :
    Integrable (fun x => coordinateGaussianDensity u x * (x j - c) ^ 2) := by
  apply (((integrable_coordinateGaussianDensity_centered_sq u j).const_mul 2).add
    ((integrable_coordinateGaussianDensity u).mul_const (2 * (u j - c) ^ 2))).mono'
    (((continuous_coordinateGaussianDensity u).mul
      (((continuous_apply j).sub continuous_const).pow 2)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  change ‖coordinateGaussianDensity u x * (x j - c) ^ 2‖ ≤
    2 * (coordinateGaussianDensity u x * (x j - u j) ^ 2) +
      coordinateGaussianDensity u x * (2 * (u j - c) ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (coordinateGaussianDensity_pos u x).le
    (sq_nonneg _))]
  have hsq : (x j - c) ^ 2 ≤ 2 * (x j - u j) ^ 2 + 2 * (u j - c) ^ 2 := by
    nlinarith [sq_nonneg ((x j - u j) - (u j - c))]
  have h := mul_le_mul_of_nonneg_left hsq (coordinateGaussianDensity_pos u x).le
  nlinarith

theorem integrable_gaussianMixtureDensity_shifted_sq (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (j : ι) (c : ℝ) :
    Integrable (fun x => gaussianMixtureDensity w u x * (x j - c) ^ 2) := by
  unfold gaussianMixtureDensity
  simp_rw [Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ (fun a _ =>
    (integrable_coordinateGaussianDensity_shifted_sq (u a) j c).const_mul (w a))

theorem integrable_gaussianMixtureMeasure_shifted_sq (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (j : ι) (c : ℝ) :
    Integrable (fun x => (x j - c) ^ 2) (gaussianMixtureMeasure w u) := by
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul]
    using integrable_gaussianMixtureDensity_shifted_sq w u j c

theorem log_coordinateGaussianDensity (u x : ι → ℝ) :
    Real.log (coordinateGaussianDensity u x) =
      ∑ j, (Real.log (Real.sqrt (2 * Real.pi))⁻¹ - (x j - u j) ^ 2 / 2) := by
  rw [coordinateGaussianDensity, Real.log_prod
    (fun j _ => (gaussianPDFReal_pos (u j) 1 (x j) one_ne_zero).ne')]
  apply Finset.sum_congr rfl
  intro j _
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Cross log densities also have finite expectation under any finite mixture. -/
theorem integrable_log_coordinateGaussianDensity (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (v : ι → ℝ) :
    Integrable (fun x => Real.log (coordinateGaussianDensity v x)) (gaussianMixtureMeasure w u) := by
  have := isProbabilityMeasure_gaussianMixtureMeasure w u hw hs
  simp_rw [log_coordinateGaussianDensity]
  exact integrable_finsetSum _ (fun j _ => (integrable_const _).sub
    ((integrable_gaussianMixtureMeasure_shifted_sq w u hw hs j (v j)).div_const 2))

theorem coordinateGaussianDensity_le_ceiling (u x : ι → ℝ) :
    coordinateGaussianDensity u x ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι := by
  unfold coordinateGaussianDensity
  have hprod : (∏ _j : ι, (Real.sqrt (2 * Real.pi))⁻¹) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι := by simp
  rw [← hprod]
  apply Finset.prod_le_prod
  · intro j _
    exact (gaussianPDFReal_pos (u j) 1 (x j) one_ne_zero).le
  · intro j _
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    have he : Real.exp (-(x j - u j) ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x j - u j)])
    simpa using mul_le_mul_of_nonneg_left he (show 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ by positivity)

theorem gaussianMixtureDensity_le_ceiling (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (x : ι → ℝ) :
    gaussianMixtureDensity w u x ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι := by
  calc
    _ ≤ ∑ a, w a * (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
        (coordinateGaussianDensity_le_ceiling (u a) x) (hw a))
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

/-- The log density is integrable, proved by an integrable upper/lower sandwich. -/
theorem integrable_log_gaussianMixtureDensity (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    Integrable (fun x => Real.log (gaussianMixtureDensity w u x)) (gaussianMixtureMeasure w u) := by
  have := isProbabilityMeasure_gaussianMixtureMeasure w u hw hs
  have hex : ∃ a, 0 < w a := by
    by_contra! h
    have hz : ∑ a, w a = 0 := Finset.sum_eq_zero (fun a _ => le_antisymm (h a) (hw a))
    linarith
  obtain ⟨a, ha⟩ := hex
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι
  have hl : Integrable (fun x => Real.log (w a) + Real.log (coordinateGaussianDensity (u a) x))
      (gaussianMixtureMeasure w u) :=
    (integrable_const _).add (integrable_log_coordinateGaussianDensity w u hw hs (u a))
  apply (hl.abs.add (integrable_const |Real.log C|)).mono'
    (((continuous_gaussianMixtureDensity w u).log
      (fun x => (gaussianMixtureDensity_pos w u hw hs x).ne')).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  have hlo : Real.log (w a) + Real.log (coordinateGaussianDensity (u a) x) ≤
      Real.log (gaussianMixtureDensity w u x) := by
    rw [← Real.log_mul ha.ne' (coordinateGaussianDensity_pos _ _).ne']
    apply Real.log_le_log (mul_pos ha (coordinateGaussianDensity_pos _ _))
    exact Finset.single_le_sum (fun b _ => mul_nonneg (hw b) (coordinateGaussianDensity_pos _ _).le)
      (Finset.mem_univ a)
  have hhi : Real.log (gaussianMixtureDensity w u x) ≤ Real.log C :=
    Real.log_le_log (gaussianMixtureDensity_pos w u hw hs x) (gaussianMixtureDensity_le_ceiling w u hw hs x)
  change |Real.log (gaussianMixtureDensity w u x)| ≤
    |Real.log (w a) + Real.log (coordinateGaussianDensity (u a) x)| + |Real.log C|
  apply abs_le.mpr
  constructor
  · have h := neg_abs_le (Real.log (w a) + Real.log (coordinateGaussianDensity (u a) x))
    linarith [abs_nonneg (Real.log C)]
  · have h := le_abs_self (Real.log C)
    linarith [abs_nonneg (Real.log (w a) + Real.log (coordinateGaussianDensity (u a) x))]

/-- The differential entropy integrand is integrable for Lebesgue measure. -/
theorem integrable_gaussianMixtureDensity_mul_log (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    Integrable (fun x => gaussianMixtureDensity w u x * Real.log (gaussianMixtureDensity w u x)) := by
  have h := integrable_log_gaussianMixtureDensity w u hw hs
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  simpa only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul] using h

/-- Differential entropy of the explicit Gaussian mixture density. Its
integrability is proved above for every normalized nonnegative weight vector. -/
noncomputable def gaussianMixtureEntropy (w : Ω → ℝ) (u : Ω → ι → ℝ) : ℝ :=
  -(∫ x, gaussianMixtureDensity w u x * Real.log (gaussianMixtureDensity w u x))

theorem gaussianMixtureEntropy_eq_neg_integral_log (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    gaussianMixtureEntropy w u = -(∫ x, Real.log (gaussianMixtureDensity w u x)
      ∂gaussianMixtureMeasure w u) := by
  rw [integral_gaussianMixtureMeasure w u hw hs]
  rfl

theorem coordinateGaussianDensity_mul_log_eq_sum (u x : ι → ℝ) :
    coordinateGaussianDensity u x * Real.log (coordinateGaussianDensity u x) =
      ∑ j, (Real.log (Real.sqrt (2 * Real.pi))⁻¹ * coordinateGaussianDensity u x -
        (1 / 2 : ℝ) * (coordinateGaussianDensity u x * (x j - u j) ^ 2)) := by
  rw [log_coordinateGaussianDensity, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem integrable_coordinateGaussianDensity_mul_log (u : ι → ℝ) :
    Integrable (fun x => coordinateGaussianDensity u x * Real.log (coordinateGaussianDensity u x)) := by
  simp_rw [coordinateGaussianDensity_mul_log_eq_sum]
  exact integrable_finsetSum _ (fun j _ => ((integrable_coordinateGaussianDensity u).const_mul _).sub
    ((integrable_coordinateGaussianDensity_centered_sq u j).const_mul _))

/-- The exact unit-Gaussian entropy integral, independent of its centre. -/
theorem integral_coordinateGaussianDensity_mul_log (u : ι → ℝ) :
    ∫ x, coordinateGaussianDensity u x * Real.log (coordinateGaussianDensity u x) =
      (Fintype.card ι : ℝ) * (Real.log (Real.sqrt (2 * Real.pi))⁻¹ - 1 / 2) := by
  simp_rw [coordinateGaussianDensity_mul_log_eq_sum]
  rw [integral_finsetSum (f := fun j x =>
    Real.log (Real.sqrt (2 * Real.pi))⁻¹ * coordinateGaussianDensity u x -
      (1 / 2 : ℝ) * (coordinateGaussianDensity u x * (x j - u j) ^ 2)) _
    (fun j _ => ((integrable_coordinateGaussianDensity u).const_mul _).sub
      ((integrable_coordinateGaussianDensity_centered_sq u j).const_mul _))]
  simp_rw [integral_sub ((integrable_coordinateGaussianDensity u).const_mul _)
    ((integrable_coordinateGaussianDensity_centered_sq u _).const_mul _),
    integral_const_mul, integral_coordinateGaussianDensity, integral_coordinateGaussianDensity_centered_sq]
  simp
  ring

/-- Mixing translates cannot reduce entropy below that of the unit Gaussian. -/
theorem gaussianMixtureEntropy_ge_gaussian (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    (Fintype.card ι : ℝ) * (1 / 2 - Real.log (Real.sqrt (2 * Real.pi))⁻¹) ≤
      gaussianMixtureEntropy w u := by
  have hp (x : ι → ℝ) : gaussianMixtureDensity w u x * Real.log (gaussianMixtureDensity w u x) ≤
      ∑ a, w a * (coordinateGaussianDensity (u a) x * Real.log (coordinateGaussianDensity (u a) x)) := by
    simpa only [smul_eq_mul, gaussianMixtureDensity] using Real.convexOn_mul_log.map_sum_le
      (t := Finset.univ) (w := w) (p := fun a => coordinateGaussianDensity (u a) x)
      (fun a _ => hw a) hs (fun a _ => (coordinateGaussianDensity_pos (u a) x).le)
  have h := integral_mono (integrable_gaussianMixtureDensity_mul_log w u hw hs)
    (integrable_finsetSum _ (fun a _ => (integrable_coordinateGaussianDensity_mul_log (u a)).const_mul (w a))) hp
  rw [integral_finsetSum _ (fun a _ => (integrable_coordinateGaussianDensity_mul_log (u a)).const_mul (w a))] at h
  simp_rw [integral_const_mul, integral_coordinateGaussianDensity_mul_log] at h
  rw [← Finset.sum_mul, hs, one_mul] at h
  unfold gaussianMixtureEntropy
  linarith

theorem gaussianMixtureEntropy_ge_gaussian_explicit (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ≤ gaussianMixtureEntropy w u := by
  have h := gaussianMixtureEntropy_ge_gaussian w u hw hs
  rw [Real.log_inv, Real.log_sqrt (by positivity)] at h
  convert h using 1
  ring

end Vtlean.Finitary
