import Vtlean.Finitary.GaussianEntropyBound

/-! # Gaussian references with arbitrary positive scalar variance

The smoothed law still uses unit noise. Only the comparison density has a
free variance, so existing unit-Gaussian moments give its exact cross entropy.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

noncomputable def coordinateVarianceGaussianDensity (s : NNReal) (u x : ι → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal (u i) s (x i)

theorem coordinateVarianceGaussianDensity_pos (s : NNReal) (hs : s ≠ 0) (u x : ι → ℝ) :
    0 < coordinateVarianceGaussianDensity s u x :=
  Finset.prod_pos (fun _i _ => gaussianPDFReal_pos _ _ _ hs)

theorem continuous_coordinateVarianceGaussianDensity (s : NNReal) (u : ι → ℝ) :
    Continuous (coordinateVarianceGaussianDensity s u) := by
  unfold coordinateVarianceGaussianDensity gaussianPDFReal
  fun_prop

theorem integrable_coordinateVarianceGaussianDensity (s : NNReal) (u : ι → ℝ) :
    Integrable (coordinateVarianceGaussianDensity s u) :=
  Integrable.fintype_prod (fun i => integrable_gaussianPDFReal (u i) s)

theorem integral_coordinateVarianceGaussianDensity (s : NNReal) (hs : s ≠ 0) (u : ι → ℝ) :
    ∫ x, coordinateVarianceGaussianDensity s u x = 1 := by
  unfold coordinateVarianceGaussianDensity
  rw [integral_fintype_prod_volume_eq_prod]
  simp [integral_gaussianPDFReal_eq_one _ hs]

theorem log_coordinateVarianceGaussianDensity (s : NNReal) (hs : s ≠ 0) (u x : ι → ℝ) :
    Real.log (coordinateVarianceGaussianDensity s u x) =
      ∑ j, (Real.log (Real.sqrt (2 * Real.pi * s))⁻¹ - (x j - u j) ^ 2 / (2 * s)) := by
  rw [coordinateVarianceGaussianDensity, Real.log_prod
    (fun j _ => (gaussianPDFReal_pos (u j) s (x j) hs).ne')]
  have hs' : (0 : ℝ) < s := by exact_mod_cast (pos_iff_ne_zero.mpr hs)
  apply Finset.sum_congr rfl
  intro j _
  simp only [gaussianPDFReal]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem coordinateVarianceGaussianDensity_le_ceiling (s : NNReal) (hs : s ≠ 0) (u x : ι → ℝ) :
    coordinateVarianceGaussianDensity s u x ≤
      (Real.sqrt (2 * Real.pi * s))⁻¹ ^ Fintype.card ι := by
  unfold coordinateVarianceGaussianDensity
  have hs' : (0 : ℝ) < s := by exact_mod_cast (pos_iff_ne_zero.mpr hs)
  have hprod : (∏ _j : ι, (Real.sqrt (2 * Real.pi * s))⁻¹) =
      (Real.sqrt (2 * Real.pi * s))⁻¹ ^ Fintype.card ι := by simp
  rw [← hprod]
  apply Finset.prod_le_prod
  · intro j _
    exact (gaussianPDFReal_pos (u j) s (x j) hs).le
  · intro j _
    simp only [gaussianPDFReal]
    have he : Real.exp (-(x j - u j) ^ 2 / (2 * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    simpa using mul_le_mul_of_nonneg_left he
      (show 0 ≤ (Real.sqrt (2 * Real.pi * s))⁻¹ by positivity)

theorem integrable_log_coordinateVarianceGaussianDensity (s : NNReal) (hs0 : s ≠ 0)
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (v : ι → ℝ) :
    Integrable (fun x => Real.log (coordinateVarianceGaussianDensity s v x))
      (gaussianMixtureMeasure w u) := by
  have := isProbabilityMeasure_gaussianMixtureMeasure w u hw hs
  simp_rw [log_coordinateVarianceGaussianDensity s hs0]
  exact integrable_finsetSum _ (fun j _ => (integrable_const _).sub
    ((integrable_gaussianMixtureMeasure_shifted_sq w u hw hs j (v j)).div_const (2 * s)))

theorem integrable_gaussianMixtureDensity_mul_log_variance (s : NNReal) (hs0 : s ≠ 0)
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (v : ι → ℝ) :
    Integrable (fun x => gaussianMixtureDensity w u x *
      Real.log (coordinateVarianceGaussianDensity s v x)) := by
  have h := integrable_log_coordinateVarianceGaussianDensity s hs0 w u hw hs v
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  simpa only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul] using h

theorem integral_gaussianMixtureDensity_mul_log_variance (s : NNReal) (hs0 : s ≠ 0)
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hs : ∑ a, w a = 1) (v : ι → ℝ) :
    ∫ x, gaussianMixtureDensity w u x * Real.log (coordinateVarianceGaussianDensity s v x) =
      (Fintype.card ι : ℝ) * Real.log (Real.sqrt (2 * Real.pi * s))⁻¹ -
        ((Fintype.card ι : ℝ) + ∑ a, w a * ∑ j, (u a j - v j) ^ 2) / (2 * s) := by
  conv_lhs => simp only [log_coordinateVarianceGaussianDensity s hs0, Finset.mul_sum,
    mul_sub, ← mul_div_assoc]
  rw [integral_finsetSum (f := fun j x => gaussianMixtureDensity w u x *
    Real.log (Real.sqrt (2 * Real.pi * s))⁻¹ - gaussianMixtureDensity w u x * (x j - v j) ^ 2 / (2 * s)) _
    (fun j _ => ((integrable_gaussianMixtureDensity w u).mul_const _).sub
      ((integrable_gaussianMixtureDensity_shifted_sq w u j (v j)).div_const (2 * s)))]
  simp only [integral_sub ((integrable_gaussianMixtureDensity w u).mul_const _)
      ((integrable_gaussianMixtureDensity_shifted_sq w u _ _).div_const (2 * s)),
    integral_mul_const, integral_div, integral_gaussianMixtureDensity,
    integral_gaussianMixtureDensity_shifted_sq w u hs, hs, one_mul,
    Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset Ω))]
  simp_rw [← Finset.mul_sum]

end Vtlean.Finitary
