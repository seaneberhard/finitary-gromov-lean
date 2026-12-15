import Vtlean.Finitary.GeneralGaussianEntropy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Convergence of general Gaussian smoothing and entropy

Almost-everywhere convergence of measurable centres gives pointwise density
convergence. A common squared-coordinate budget justifies entropy convergence
by an actual integrable Gaussian envelope.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Changing centres on a null set changes no smoothing density. -/
theorem generalGaussianDensity_congr_ae (μ : Measure Ω)
    (u v : Ω → ι → ℝ) (h : u =ᵐ[μ] v) (x : ι → ℝ) :
    generalGaussianDensity μ u x = generalGaussianDensity μ v x := by
  apply integral_congr_ae
  exact h.mono fun _a ha => congrArg (fun z => coordinateGaussianDensity z x) ha

/-- Changing centres on a null set changes no smoothing entropy. -/
theorem generalGaussianEntropy_congr_ae (μ : Measure Ω)
    (u v : Ω → ι → ℝ) (h : u =ᵐ[μ] v) :
    generalGaussianEntropy μ u = generalGaussianEntropy μ v := by
  unfold generalGaussianEntropy
  simp_rw [generalGaussianDensity_congr_ae μ u v h]

/-- Density convergence needs no boundedness or moment hypothesis on the centres. -/
theorem tendsto_generalGaussianDensity (μ : Measure Ω) [IsFiniteMeasure μ]
    (u : ℕ → Ω → ι → ℝ) (v : Ω → ι → ℝ)
    (hu : ∀ n, Measurable (u n))
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => u n a) atTop (𝓝 (v a))) (x : ι → ℝ) :
    Tendsto (fun n => generalGaussianDensity μ (u n) x) atTop
      (𝓝 (generalGaussianDensity μ v x)) := by
  apply tendsto_integral_of_dominated_convergence
    (F := fun n a => coordinateGaussianDensity (u n a) x)
    (f := fun a => coordinateGaussianDensity (v a) x)
    (fun _ => (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)
  · intro n
    exact (integrable_coordinateGaussianKernel_center μ (u n) (hu n) x).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_pos (coordinateGaussianDensity_pos _ _)]
      exact coordinateGaussianDensity_le_ceiling _ _
  · filter_upwards [hlim] with a ha
    have hc : Continuous (fun y : ι → ℝ => coordinateGaussianDensity y x) := by
      unfold coordinateGaussianDensity gaussianPDFReal
      fun_prop
    exact (hc.tendsto (v a)).comp ha

/-- A common centre budget gives a common genuine entropy-integrand majorant. -/
theorem norm_generalGaussianDensity_mul_log_le_envelope
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ι → ℝ) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) (x : ι → ℝ) :
    ‖generalGaussianDensity μ u x * Real.log (generalGaussianDensity μ u x)‖ ≤
      (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (M / 2)) ^ Fintype.card ι) *
        (gaussianWideEnvelope x *
          ((Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi))⁻¹| +
            (Fintype.card ι : ℝ) * M +
            |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)| + ∑ j, x j ^ 2)) := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (generalGaussianDensity_pos μ u hu x),
    Real.norm_eq_abs]
  have hd := generalGaussianDensity_le_wideEnvelope μ u hu M hM x
  have hl := abs_log_generalGaussianDensity_le_radius μ u hu M hM0 hM x
  calc
    _ ≤ _ := mul_le_mul hd hl (abs_nonneg _)
      (mul_nonneg (by positivity) (gaussianWideEnvelope_pos x).le)
    _ = _ := by ring

/-- Actual entropy integrals converge under a common almost-everywhere centre budget. -/
theorem tendsto_generalGaussianEntropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : ℕ → Ω → ι → ℝ) (v : Ω → ι → ℝ)
    (hu : ∀ n, Measurable (u n)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ n, ∀ᵐ a ∂μ, ∀ j, u n a j ^ 2 ≤ M)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => u n a) atTop (𝓝 (v a))) :
    Tendsto (fun n => generalGaussianEntropy μ (u n)) atTop
      (𝓝 (generalGaussianEntropy μ v)) := by
  let C := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (M / 2)) ^ Fintype.card ι
  let K := (Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi))⁻¹| +
    (Fintype.card ι : ℝ) * M +
    |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)|
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n x => generalGaussianDensity μ (u n) x *
      Real.log (generalGaussianDensity μ (u n) x))
    (f := fun x => generalGaussianDensity μ v x * Real.log (generalGaussianDensity μ v x))
    (fun x => C * (gaussianWideEnvelope x * (K + ∑ j, x j ^ 2)))
    (fun n => (Real.continuous_mul_log.comp
      (continuous_generalGaussianDensity μ (u n) (hu n))).aestronglyMeasurable)
    ((integrable_gaussianWideEnvelope_radius K).const_mul C)
    (fun n => Filter.Eventually.of_forall fun x =>
      norm_generalGaussianDensity_mul_log_le_envelope μ (u n) (hu n) M hM0 (hM n) x)
    (Filter.Eventually.of_forall fun x =>
      (Real.continuous_mul_log.tendsto (generalGaussianDensity μ v x)).comp
        (tendsto_generalGaussianDensity μ u v hu hlim x))
  exact h.neg

end Vtlean.Finitary
