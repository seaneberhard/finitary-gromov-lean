import Vtlean.Finitary.GaussianEntropy
import Vtlean.Finitary.GaussianInterpolationMass

/-! # Second log moments of finite Gaussian mixtures

The lower component bound and Gaussian ceiling control the logarithm in L².
Fourth Gaussian moments discharge the needed quadratic-log square integrability.
-/
namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

theorem integrable_gaussianPDFReal_shifted_fourth (u c : ℝ) :
    Integrable (fun x => gaussianPDFReal u 1 x * (x - c) ^ 4) := by
  have h := ((memLp_id_gaussianReal (μ := u) (v := 1) 4).sub (memLp_const c)).integrable_norm_pow
    (by norm_num : (4 : ℕ) ≠ 0)
  rw [gaussianReal_of_var_ne_zero u one_ne_zero] at h
  have h' := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF u 1) (Filter.Eventually.of_forall
      (fun _ => gaussianPDF_lt_top))).mp h
  simpa only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul,
    Real.norm_eq_abs, Pi.sub_apply, id_eq, show 4 = 2 * (2 : ℕ) from rfl, pow_mul, sq_abs] using h'

theorem integrable_coordinateGaussianDensity_shifted_fourth (u : ι → ℝ) (j : ι) (c : ℝ) :
    Integrable (fun x => coordinateGaussianDensity u x * (x j - c) ^ 4) := by
  classical
  simp_rw [coordinateGaussianDensity_mul_coordinate u _ j (fun y => (y - c) ^ 4)]
  apply Integrable.fintype_prod (μ := fun _ => volume)
    (f := fun i y => gaussianPDFReal (u i) 1 y * (if i = j then (y - c) ^ 4 else 1))
  intro i
  by_cases hi : i = j
  · subst i
    simpa using integrable_gaussianPDFReal_shifted_fourth (u j) c
  · simpa [hi] using integrable_gaussianPDFReal (u i) 1

theorem integrable_gaussianMixtureDensity_shifted_fourth
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (j : ι) (c : ℝ) :
    Integrable (fun x => gaussianMixtureDensity w u x * (x j - c) ^ 4) := by
  unfold gaussianMixtureDensity
  simp_rw [Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ (fun a _ =>
    (integrable_coordinateGaussianDensity_shifted_fourth (u a) j c).const_mul (w a))

/-- Each shifted squared coordinate is square-integrable under a Gaussian mixture. -/
theorem memLp_gaussianMixtureMeasure_shifted_sq (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (j : ι) (c : ℝ) :
    MemLp (fun x => (x j - c) ^ 2) 2 (gaussianMixtureMeasure w u) := by
  apply (memLp_two_iff_integrable_sq ((((continuous_apply j).sub continuous_const).pow 2).aestronglyMeasurable)).mpr
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul,
    ← pow_mul, show 2 * 2 = (4 : ℕ) from rfl] using
      integrable_gaussianMixtureDensity_shifted_fourth w u j c

/-- Cross log Gaussian densities lie in L² for every finite mixture. -/
theorem memLp_log_coordinateGaussianDensity (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (v : ι → ℝ) :
    MemLp (fun x => Real.log (coordinateGaussianDensity v x)) 2 (gaussianMixtureMeasure w u) := by
  have := isProbabilityMeasure_gaussianMixtureMeasure w u hw hs
  simp_rw [log_coordinateGaussianDensity]
  exact memLp_finsetSum Finset.univ (fun j _ => (memLp_const _).sub
    (by
      simpa only [div_eq_mul_inv, mul_comm] using
        (memLp_gaussianMixtureMeasure_shifted_sq w u hw hs j (v j)).const_mul (2 : ℝ)⁻¹))

/-- The actual log mixture density lies in L² under its own smoothed law. -/
theorem memLp_log_gaussianMixtureDensity (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    MemLp (fun x => Real.log (gaussianMixtureDensity w u x)) 2 (gaussianMixtureMeasure w u) := by
  have := isProbabilityMeasure_gaussianMixtureMeasure w u hw hs
  have hex : ∃ a, 0 < w a := by
    by_contra! h
    have hz : ∑ a, w a = 0 := Finset.sum_eq_zero (fun a _ => le_antisymm (h a) (hw a))
    linarith
  obtain ⟨a, ha⟩ := hex
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι
  have hl : MemLp (fun x => Real.log (w a) + Real.log (coordinateGaussianDensity (u a) x))
      2 (gaussianMixtureMeasure w u) :=
    (memLp_const (p := 2) (μ := gaussianMixtureMeasure w u) (Real.log (w a))).add
      (memLp_log_coordinateGaussianDensity w u hw hs (u a))
  apply (hl.abs.add (memLp_const (p := 2) (μ := gaussianMixtureMeasure w u) |Real.log C|)).mono'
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
  · linarith [neg_abs_le (Real.log (w a) + Real.log (coordinateGaussianDensity (u a) x)),
      abs_nonneg (Real.log C)]
  · linarith [le_abs_self (Real.log C),
      abs_nonneg (Real.log (w a) + Real.log (coordinateGaussianDensity (u a) x))]

end Vtlean.Finitary
