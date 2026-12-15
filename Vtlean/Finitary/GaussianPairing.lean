import Vtlean.Finitary.GaussianVelocity

/-! # The velocity--score bound for Gaussian entropy interpolation

This proves the numerical integral bound; differentiating entropy and
integration by parts are separate obligations.
-/
namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- Integrated Cauchy--Schwarz for two nonnegative real L² functions. -/
theorem integral_mul_le_sqrt_sq_mul_sqrt_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    (by norm_num [Real.holderConjugate_iff])
    (Filter.Eventually.of_forall hf₀) (Filter.Eventually.of_forall hg₀)
    (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h

/-- The actual posterior velocity paired with the actual Gaussian score has
absolute integral at most `sqrt(dimension * mean squared displacement)`. -/
theorem gaussianMixtureVelocity_score_integrable_and_bound
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    Integrable (fun x => |∑ j, gaussianMixtureVelocity w u v x j * gaussianMixtureScore w u x j|)
      (gaussianMixtureMeasure w u) ∧
    ∫ x, |∑ j, gaussianMixtureVelocity w u v x j * gaussianMixtureScore w u x j|
      ∂gaussianMixtureMeasure w u ≤
        Real.sqrt (∑ a, w a * ∑ j, v a j ^ 2) * Real.sqrt (Fintype.card ι) := by
  let A := fun x => Real.sqrt (∑ j, gaussianMixtureVelocity w u v x j ^ 2)
  let B := fun x => Real.sqrt (∑ j, gaussianMixtureScore w u x j ^ 2)
  have hA : Continuous A :=
    (continuous_finsetSum Finset.univ (fun j _ => (continuous_gaussianMixtureVelocity w u v hw hs j).pow 2)).sqrt
  have hB : Continuous B :=
    (continuous_finsetSum Finset.univ (fun j _ => (continuous_gaussianMixtureScore w u hw hs j).pow 2)).sqrt
  have hAsq (x) : A x ^ 2 = ∑ j, gaussianMixtureVelocity w u v x j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hBsq (x) : B x ^ 2 = ∑ j, gaussianMixtureScore w u x j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hAm : MemLp A 2 (gaussianMixtureMeasure w u) := by
    apply (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mpr
    simp_rw [hAsq]
    exact integrable_gaussianMixtureVelocity_square w u v hw hs
  have hBm : MemLp B 2 (gaussianMixtureMeasure w u) := by
    apply (memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mpr
    simp_rw [hBsq]
    exact integrable_gaussianMixtureScore_square w u hw hs
  have hp (x) : |∑ j, gaussianMixtureVelocity w u v x j * gaussianMixtureScore w u x j| ≤
      A x * B x := by
    calc
      _ ≤ ∑ j, |gaussianMixtureVelocity w u v x j * gaussianMixtureScore w u x j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ A x * B x := by
        simpa only [abs_mul, sq_abs, A, B] using
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
            (fun j => |gaussianMixtureVelocity w u v x j|) (fun j => |gaussianMixtureScore w u x j|)
  have hprod : Integrable (fun x => A x * B x) (gaussianMixtureMeasure w u) := hAm.integrable_mul hBm
  have hpair : Integrable (fun x => |∑ j, gaussianMixtureVelocity w u v x j * gaussianMixtureScore w u x j|)
      (gaussianMixtureMeasure w u) := by
    apply hprod.mono' ?_ (Filter.Eventually.of_forall (fun x => ?_))
    · exact ((continuous_finsetSum Finset.univ (fun j _ =>
        (continuous_gaussianMixtureVelocity w u v hw hs j).mul
          (continuous_gaussianMixtureScore w u hw hs j))).abs).aestronglyMeasurable
    · simpa only [Real.norm_eq_abs, abs_abs] using hp x
  refine ⟨hpair, ?_⟩
  calc
    _ ≤ ∫ x, A x * B x ∂gaussianMixtureMeasure w u := integral_mono hpair hprod hp
    _ ≤ Real.sqrt (∫ x, A x ^ 2 ∂gaussianMixtureMeasure w u) *
        Real.sqrt (∫ x, B x ^ 2 ∂gaussianMixtureMeasure w u) :=
      integral_mul_le_sqrt_sq_mul_sqrt_sq hAm hBm (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    _ ≤ _ := by
      simp_rw [hAsq, hBsq]
      exact mul_le_mul (Real.sqrt_le_sqrt (integral_gaussianMixtureVelocity_square_le w u v hw hs))
        (Real.sqrt_le_sqrt (integral_gaussianMixtureScore_square_le_card w u hw hs))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The absolute velocity--score pairing satisfies the dimension bound. -/
theorem integral_abs_gaussianMixtureVelocity_score_le
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    ∫ x, |∑ j, gaussianMixtureVelocity w u v x j * gaussianMixtureScore w u x j|
      ∂gaussianMixtureMeasure w u ≤
        Real.sqrt (∑ a, w a * ∑ j, v a j ^ 2) * Real.sqrt (Fintype.card ι) :=
  (gaussianMixtureVelocity_score_integrable_and_bound w u v hw hs).2

/-- Cancellation of the positive density turns posterior velocity into flux. -/
theorem gaussianMixtureDensity_mul_velocity (w : Ω → ℝ) (u v : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (x : ι → ℝ) (j : ι) :
    gaussianMixtureDensity w u x * gaussianMixtureVelocity w u v x j =
      gaussianMixtureFlux w u v x j := by
  unfold gaussianMixtureVelocity
  exact mul_div_cancel₀ _ (gaussianMixtureDensity_pos w u hw hs x).ne'

/-- The density-weighted pairing is precisely flux paired with score. -/
theorem integral_abs_gaussianMixtureFlux_score_eq
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    (∫ x, |∑ j, gaussianMixtureFlux w u v x j * gaussianMixtureScore w u x j|) =
      ∫ x, |∑ j, gaussianMixtureVelocity w u v x j * gaussianMixtureScore w u x j|
        ∂gaussianMixtureMeasure w u := by
  rw [integral_gaussianMixtureMeasure w u hw hs]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [← abs_of_pos (gaussianMixtureDensity_pos w u hw hs x), ← abs_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, gaussianMixtureDensity_mul_velocity w u v hw hs]

/-- The flux--score pairing is absolutely integrable against Lebesgue measure. -/
theorem integrable_abs_gaussianMixtureFlux_score
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    Integrable (fun x => |∑ j, gaussianMixtureFlux w u v x j * gaussianMixtureScore w u x j|) := by
  have h := (gaussianMixtureVelocity_score_integrable_and_bound w u v hw hs).1
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  simp only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul] at h
  apply h.congr
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [← abs_of_pos (gaussianMixtureDensity_pos w u hw hs x), ← abs_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, gaussianMixtureDensity_mul_velocity w u v hw hs]

/-- Uniform bound for the flux--score integral that occurs after entropy
integration by parts, with all mixture quantities explicitly constructed. -/
theorem integral_abs_gaussianMixtureFlux_score_le
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    ∫ x, |∑ j, gaussianMixtureFlux w u v x j * gaussianMixtureScore w u x j| ≤
      Real.sqrt (∑ a, w a * ∑ j, v a j ^ 2) * Real.sqrt (Fintype.card ι) := by
  rw [integral_abs_gaussianMixtureFlux_score_eq w u v hw hs]
  exact integral_abs_gaussianMixtureVelocity_score_le w u v hw hs

end Vtlean.Finitary
