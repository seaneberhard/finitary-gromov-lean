import Vtlean.Finitary.GeneralGaussianIntrinsic
import Vtlean.Finitary.GeneralGaussianEntropyLower

/-! # Finite entropy and the Gaussian lower bound in intrinsic Hilbert-space volume -/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι κ E Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every coordinate squared is bounded by the intrinsic squared norm. -/
theorem orthonormal_coordinate_sq_le_norm_sq (b : OrthonormalBasis ι ℝ E) (x : E) (j : ι) :
    (b.repr x j) ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := Finset.single_le_sum (fun i _ => sq_nonneg (b.repr x i)) (Finset.mem_univ j)
  have hs : ∑ i, (b.repr x i) ^ 2 = ‖x‖ ^ 2 := by
    simpa only [map_zero, PiLp.zero_apply, sub_zero] using orthonormal_coordinates_sq_distance b x 0
  exact h.trans_eq hs

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An intrinsic almost-everywhere norm budget supplies the coordinate budget. -/
theorem orthonormal_generalGaussian_coord_budget (b : OrthonormalBasis ι ℝ E)
    (μ : Measure Ω) (u : Ω → E) (M : ℝ) (hM : ∀ᵐ a ∂μ, ‖u a‖ ^ 2 ≤ M) :
    ∀ᵐ a ∂μ, ∀ j, (b.repr (u a) j) ^ 2 ≤ M :=
  hM.mono fun a ha j => (orthonormal_coordinate_sq_le_norm_sq b (u a) j).trans ha

/-- Intrinsic-volume differential entropy of the actual general smoothing law. -/
noncomputable def orthonormalGeneralGaussianEntropy (b : OrthonormalBasis ι ℝ E)
    (μ : Measure Ω) (u : Ω → E) : ℝ :=
  -(∫ x : E, orthonormalGeneralGaussianDensity b μ u x *
    Real.log (orthonormalGeneralGaussianDensity b μ u x))

/-- Intrinsic and coordinate entropy integrals agree. -/
theorem orthonormalGeneralGaussianEntropy_eq (b : OrthonormalBasis ι ℝ E)
    (μ : Measure Ω) (u : Ω → E) :
    orthonormalGeneralGaussianEntropy b μ u =
      generalGaussianEntropy μ (fun a i => b.repr (u a) i) := by
  unfold orthonormalGeneralGaussianEntropy orthonormalGeneralGaussianDensity
  rw [integral_orthonormal_coordinates b (fun y =>
    generalGaussianDensity μ (fun a i => b.repr (u a) i) y *
    Real.log (generalGaussianDensity μ (fun a i => b.repr (u a) i) y))]
  rfl

/-- The intrinsic entropy integral has no dependence on the chosen orthonormal basis. -/
theorem orthonormalGeneralGaussianEntropy_basis_independent
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E)
    (μ : Measure Ω) (u : Ω → E) :
    orthonormalGeneralGaussianEntropy b μ u = orthonormalGeneralGaussianEntropy c μ u := by
  unfold orthonormalGeneralGaussianEntropy
  simp_rw [orthonormalGeneralGaussianDensity_basis_independent b c]

/-- The intrinsic entropy integrand is integrable under an almost-everywhere norm budget. -/
theorem integrable_orthonormalGeneralGaussian_mul_log
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ‖u a‖ ^ 2 ≤ M) :
    Integrable (fun x : E => orthonormalGeneralGaussianDensity b μ u x *
      Real.log (orthonormalGeneralGaussianDensity b μ u x)) :=
  (orthonormal_coordinates_measurePreserving b).integrable_comp_of_integrable
    (integrable_generalGaussianDensity_mul_log μ _ (by fun_prop) M hM0
      (orthonormal_generalGaussian_coord_budget b μ u M hM))

/-- The intrinsic squared-log integrand is integrable as well. -/
theorem integrable_orthonormalGeneralGaussian_mul_log_sq
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ‖u a‖ ^ 2 ≤ M) :
    Integrable (fun x : E => orthonormalGeneralGaussianDensity b μ u x *
      Real.log (orthonormalGeneralGaussianDensity b μ u x) ^ 2) :=
  (orthonormal_coordinates_measurePreserving b).integrable_comp_of_integrable
    (integrable_generalGaussianDensity_mul_log_sq μ _ (by fun_prop) M hM0
      (orthonormal_generalGaussian_coord_budget b μ u M hM))

/-- The intrinsic log density is square integrable under the actual smoothing measure. -/
theorem memLp_log_orthonormalGeneralGaussianDensity
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ‖u a‖ ^ 2 ≤ M) :
    MemLp (fun x : E => Real.log (orthonormalGeneralGaussianDensity b μ u x)) 2
      (volume.withDensity (fun x => ENNReal.ofReal (orthonormalGeneralGaussianDensity b μ u x))) := by
  apply (memLp_two_iff_integrable_sq
    ((continuous_orthonormalGeneralGaussianDensity b μ u hu).log
      (fun x => (orthonormalGeneralGaussianDensity_pos b μ u hu x).ne')).aestronglyMeasurable).2
  rw [integrable_withDensity_iff_integrable_smul'
    (continuous_orthonormalGeneralGaussianDensity b μ u hu).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (orthonormalGeneralGaussianDensity_pos b μ u hu _).le, smul_eq_mul]
    using integrable_orthonormalGeneralGaussian_mul_log_sq b μ u hu M hM0 hM

/-- Intrinsic entropy exceeds the exact standard Gaussian entropy. -/
theorem orthonormalGeneralGaussianEntropy_ge_gaussian
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ‖u a‖ ^ 2 ≤ M) :
    (Module.finrank ℝ E : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ≤
      orthonormalGeneralGaussianEntropy b μ u := by
  rw [orthonormalGeneralGaussianEntropy_eq, Module.finrank_eq_card_basis b.toBasis]
  exact generalGaussianEntropy_ge_gaussian_explicit μ _ (by fun_prop) M hM0
    (orthonormal_generalGaussian_coord_budget b μ u M hM)

/-- Ordinary almost-everywhere bounded random vectors have finite intrinsic entropy. -/
theorem integrable_orthonormalGeneralGaussian_mul_log_of_bounded
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) (B : ℝ)
    (hB : ∀ᵐ a ∂μ, ‖u a‖ ≤ B) :
    Integrable (fun x : E => orthonormalGeneralGaussianDensity b μ u x *
      Real.log (orthonormalGeneralGaussianDensity b μ u x)) :=
  integrable_orthonormalGeneralGaussian_mul_log b μ u hu (B ^ 2) (sq_nonneg B)
    (hB.mono fun _a ha => pow_le_pow_left₀ (norm_nonneg _) ha 2)

/-- The Gaussian lower bound holds for every bounded random vector in the manuscript's setting. -/
theorem orthonormalGeneralGaussianEntropy_ge_gaussian_of_bounded
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) (B : ℝ)
    (hB : ∀ᵐ a ∂μ, ‖u a‖ ≤ B) :
    (Module.finrank ℝ E : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ≤
      orthonormalGeneralGaussianEntropy b μ u :=
  orthonormalGeneralGaussianEntropy_ge_gaussian b μ u hu (B ^ 2) (sq_nonneg B)
    (hB.mono fun _a ha => pow_le_pow_left₀ (norm_nonneg _) ha 2)

/-- The entropy integral is negative log-density expectation of the actual noisy vector. -/
theorem orthonormalGeneralGaussianEntropy_eq_neg_sampled_log
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) :
    orthonormalGeneralGaussianEntropy b μ u =
      -(∫ z, Real.log (orthonormalGeneralGaussianDensity b μ u (z.2 + u z.1))
        ∂μ.prod (stdGaussian E)) := by
  have hc := continuous_orthonormalGeneralGaussianDensity b μ u hu
  have hi : (∫ x, Real.log (orthonormalGeneralGaussianDensity b μ u x)
      ∂volume.withDensity (fun x => ENNReal.ofReal (orthonormalGeneralGaussianDensity b μ u x))) =
      ∫ x, orthonormalGeneralGaussianDensity b μ u x *
        Real.log (orthonormalGeneralGaussianDensity b μ u x) := by
    rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (orthonormalGeneralGaussianDensity_pos b μ u hu _).le, smul_eq_mul]
  unfold orthonormalGeneralGaussianEntropy
  rw [← hi, orthonormalGeneralGaussian_withDensity_independent b μ u hu,
    integral_map (by fun_prop)
      (hc.log (fun x => (orthonormalGeneralGaussianDensity_pos b μ u hu x).ne')).aestronglyMeasurable]

/-- The sampled log density is genuinely integrable under independent centre and noise sampling. -/
theorem integrable_log_orthonormalGeneralGaussian_sampled
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ‖u a‖ ^ 2 ≤ M) :
    Integrable (fun z : Ω × E => Real.log (orthonormalGeneralGaussianDensity b μ u (z.2 + u z.1)))
      (μ.prod (stdGaussian E)) := by
  let := isProbabilityMeasure_orthonormalGeneralGaussian b μ u hu
  have hi := (memLp_log_orthonormalGeneralGaussianDensity b μ u hu M hM0 hM).integrable
    (by norm_num : (1 : ENNReal) ≤ 2)
  rw [orthonormalGeneralGaussian_withDensity_independent b μ u hu] at hi
  exact hi.comp_measurable (by fun_prop)

end Vtlean.Finitary
