import Vtlean.Finitary.GaussianLogMoments

/-! # An integrable wide Gaussian envelope

The envelope has Gaussian decay at variance two. Its quadratic-coordinate
polynomials have finite second moments, so products of two affine functions
of the squared Euclidean radius remain integrable against the envelope.
-/
namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

noncomputable def gaussianWideEnvelope (x : ι → ℝ) : ℝ :=
  ∏ j, Real.exp (-(x j) ^ 2 / 4)

theorem gaussianWideEnvelope_pos (x : ι → ℝ) : 0 < gaussianWideEnvelope x :=
  Finset.prod_pos (fun _ _ => Real.exp_pos _)

theorem continuous_gaussianWideEnvelope : Continuous (gaussianWideEnvelope : (ι → ℝ) → ℝ) := by
  unfold gaussianWideEnvelope
  fun_prop

theorem integrable_gaussianWideKernel : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 4)) := by
  have h := (integrable_gaussianPDFReal 0 2).const_mul (Real.sqrt (4 * Real.pi))
  convert h using 1
  funext x
  simp only [gaussianPDFReal, NNReal.coe_ofNat, sub_zero,
    show 2 * Real.pi * 2 = 4 * Real.pi by ring]
  field_simp
  norm_num

theorem integrable_gaussianWideKernel_fourth :
    Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 4) * x ^ 4) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 2) 4).integrable_norm_pow
    (by norm_num : (4 : ℕ) ≠ 0)
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (2 : NNReal) ≠ 0)] at h
  have h' := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 2) (Filter.Eventually.of_forall
      (fun _ => gaussianPDF_lt_top))).mp h
  have hp : Integrable (fun x : ℝ => gaussianPDFReal 0 2 x * x ^ 4) := by
    simpa only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul,
      Real.norm_eq_abs, id_eq, show 4 = 2 * (2 : ℕ) from rfl, pow_mul, sq_abs] using h'
  convert hp.const_mul (Real.sqrt (4 * Real.pi)) using 1
  funext x
  simp only [gaussianPDFReal, NNReal.coe_ofNat, sub_zero,
    show 2 * Real.pi * 2 = 4 * Real.pi by ring]
  field_simp
  norm_num

theorem integrable_gaussianWideEnvelope : Integrable (gaussianWideEnvelope : (ι → ℝ) → ℝ) :=
  Integrable.fintype_prod (fun _ => integrable_gaussianWideKernel)

theorem integrable_gaussianWideEnvelope_coordinate_fourth (j : ι) :
    Integrable (fun x => gaussianWideEnvelope x * x j ^ 4) := by
  classical
  have heq (x : ι → ℝ) : gaussianWideEnvelope x * x j ^ 4 =
      ∏ i, Real.exp (-(x i) ^ 2 / 4) * (if i = j then x i ^ 4 else 1) := by
    rw [Finset.prod_mul_distrib]
    simp [gaussianWideEnvelope]
  simp_rw [heq]
  apply Integrable.fintype_prod (μ := fun _ => volume)
    (f := fun i y => Real.exp (-y ^ 2 / 4) * (if i = j then y ^ 4 else 1))
  intro i
  by_cases hi : i = j
  · simpa [hi] using integrable_gaussianWideKernel_fourth
  · simpa [hi] using integrable_gaussianWideKernel

/-- Any product of two affine functions of the squared radius has a Gaussian
integrable envelope, including all cross-coordinate fourth-degree terms. -/
theorem integrable_gaussianWideEnvelope_radius_product (K L : ℝ) :
    Integrable (fun x : ι → ℝ => gaussianWideEnvelope x *
      ((K + ∑ j, x j ^ 2) * (L + ∑ j, x j ^ 2))) := by
  let μ := volume.withDensity (fun x : ι → ℝ => ENNReal.ofReal (gaussianWideEnvelope x))
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable continuous_gaussianWideEnvelope.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => (gaussianWideEnvelope_pos x).le))).mpr
        integrable_gaussianWideEnvelope)
  have hcoord (j : ι) : MemLp (fun x : ι → ℝ => x j ^ 2) 2 μ := by
    apply (memLp_two_iff_integrable_sq ((continuous_apply j).pow 2).aestronglyMeasurable).mpr
    rw [show μ = volume.withDensity (fun x : ι → ℝ => ENNReal.ofReal (gaussianWideEnvelope x)) from rfl,
      integrable_withDensity_iff_integrable_smul' continuous_gaussianWideEnvelope.measurable.ennreal_ofReal
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simpa only [ENNReal.toReal_ofReal (gaussianWideEnvelope_pos _).le, smul_eq_mul,
      ← pow_mul, show 2 * 2 = (4 : ℕ) from rfl] using integrable_gaussianWideEnvelope_coordinate_fourth j
  have hr := memLp_finsetSum Finset.univ (fun j _ => hcoord j)
  have h := ((memLp_const (p := 2) (μ := μ) K).add hr).integrable_mul
    ((memLp_const (p := 2) (μ := μ) L).add hr)
  rw [show μ = volume.withDensity (fun x : ι → ℝ => ENNReal.ofReal (gaussianWideEnvelope x)) from rfl,
    integrable_withDensity_iff_integrable_smul' continuous_gaussianWideEnvelope.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  simpa only [ENNReal.toReal_ofReal (gaussianWideEnvelope_pos _).le, smul_eq_mul,
    Pi.add_apply, Pi.mul_apply] using h

/-- Completing the square bounds a translated unit Gaussian by a wider tail. -/
theorem gaussianPDFReal_unit_le_wideKernel (u x : ℝ) :
    gaussianPDFReal u 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (u ^ 2 / 2) * Real.exp (-x ^ 2 / 4) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (x - 2 * u)]

/-- A common squared-mean budget gives a uniform coordinate-product bound. -/
theorem coordinateGaussianDensity_le_wideEnvelope (u x : ι → ℝ) (M : ℝ)
    (hM : ∀ j, u j ^ 2 ≤ M) :
    coordinateGaussianDensity u x ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (M / 2)) ^ Fintype.card ι * gaussianWideEnvelope x := by
  unfold coordinateGaussianDensity gaussianWideEnvelope
  have hscalar (j : ι) : gaussianPDFReal (u j) 1 (x j) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (M / 2) * Real.exp (-(x j) ^ 2 / 4) := by
    apply (gaussianPDFReal_unit_le_wideKernel (u j) (x j)).trans
    gcongr
    exact hM j
  have hprod := Finset.prod_le_prod
    (fun j (_ : j ∈ Finset.univ) => (gaussianPDFReal_nonneg (u j) 1 (x j)))
    (fun j (_ : j ∈ Finset.univ) => hscalar j)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_pow] using hprod

end Vtlean.Finitary
