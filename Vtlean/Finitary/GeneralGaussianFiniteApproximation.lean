import Vtlean.Finitary.GeneralGaussianConvergence
import Vtlean.Finitary.GaussianPMFContinuity
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-! # Actual coupled finite approximations for general Gaussian entropy

Simple functions on the original probability space retain the joint coupling.
Their genuine finite pushforward laws invoke the proved finite-PMF inequality.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Entropy depends only on the actual pushforward law of the centres. -/
theorem generalGaussianEntropy_map {Λ : Type*} [MeasurableSpace Λ]
    (μ : Measure Ω) (v : Ω → Λ) (hv : Measurable v)
    (u : Λ → ι → ℝ) (hu : Measurable u) :
    generalGaussianEntropy (μ.map v) u = generalGaussianEntropy μ (u ∘ v) := by
  unfold generalGaussianEntropy
  simp_rw [generalGaussianDensity_map μ v hv u hu]

/-- A simple coupled vector has an actual finite probability law, so the finite
entropy-continuity bound holds with its original probability-space expectation. -/
theorem abs_generalGaussianEntropy_simple_sub_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : SimpleFunc Ω ((ι → ℝ) × (ι → ℝ))) :
    |generalGaussianEntropy μ (fun a => (f a).2) -
      generalGaussianEntropy μ (fun a => (f a).1)| ≤
        Real.sqrt (∫ a, ∑ j, ((f a).2 j - (f a).1 j) ^ 2 ∂μ) *
          Real.sqrt (Fintype.card ι) := by
  classical
  let T : Ω → ↥f.range := fun a => ⟨f a, f.mem_range_self a⟩
  have hT : Measurable T := f.measurable.subtype_mk
  let ν := μ.map T
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hT.aemeasurable
  let p := ν.toPMF
  let hp : p.support.Finite := Set.toFinite _
  let u : ↥f.range → ι → ℝ := fun a => a.val.1
  let v : ↥f.range → ι → ℝ := fun a => a.val.2
  have hu : Measurable u := measurable_fst.comp measurable_subtype_coe
  have hv : Measurable v := measurable_snd.comp measurable_subtype_coe
  have h := abs_finitePMFGaussianEntropy_sub_le p hp u v
  rw [← generalGaussianEntropy_finitePMF p hp v,
    ← generalGaussianEntropy_finitePMF p hp u] at h
  change |generalGaussianEntropy ν.toPMF.toMeasure v -
    generalGaussianEntropy ν.toPMF.toMeasure u| ≤
      Real.sqrt (∫ a, ∑ j, (v a j - u a j) ^ 2 ∂ν.toPMF.toMeasure) *
        Real.sqrt (Fintype.card ι) at h
  simp only [Measure.toPMF_toMeasure] at h
  rw [generalGaussianEntropy_map μ T hT v hv,
    generalGaussianEntropy_map μ T hT u hu,
    integral_map hT.aemeasurable (by fun_prop)] at h
  exact h

/-- There are genuine simple coupled approximations within the same common
coordinate budget, converging almost everywhere to both original vectors. -/
theorem exists_generalGaussian_coupled_simple_approximation
    (μ : Measure Ω) (u v : Ω → ι → ℝ) (hu : Measurable u) (hv : Measurable v)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hMu : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M)
    (hMv : ∀ᵐ a ∂μ, ∀ j, v a j ^ 2 ≤ M) :
    ∃ f : ℕ → SimpleFunc Ω ((ι → ℝ) × (ι → ℝ)),
      (∀ n a j, (f n a).1 j ^ 2 ≤ M ∧ (f n a).2 j ^ 2 ≤ M) ∧
      (∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (u a, v a))) := by
  let s : Set ((ι → ℝ) × (ι → ℝ)) :=
    {z | ∀ j, z.1 j ^ 2 ≤ M ∧ z.2 j ^ 2 ≤ M}
  have h0 : (0 : (ι → ℝ) × (ι → ℝ)) ∈ s := by
    intro j
    simpa using And.intro hM0 hM0
  let f := SimpleFunc.approxOn (fun a => (u a, v a)) (hu.prodMk hv) s 0 h0
  refine ⟨f, ?_, ?_⟩
  · intro n a
    exact SimpleFunc.approxOn_mem (hu.prodMk hv) h0 n a
  · filter_upwards [hMu, hMv] with a hau hav
    exact SimpleFunc.tendsto_approxOn (hu.prodMk hv) h0
      (subset_closure (fun j => ⟨hau j, hav j⟩))

/-- A common coordinate budget bounds actual squared displacement pointwise. -/
theorem generalGaussian_displacement_le (u v : ι → ℝ) (M : ℝ)
    (hu : ∀ j, u j ^ 2 ≤ M) (hv : ∀ j, v j ^ 2 ≤ M) :
    ∑ j, (v j - u j) ^ 2 ≤ (Fintype.card ι : ℝ) * (4 * M) := by
  calc
    _ ≤ ∑ _j : ι, (4 * M) := Finset.sum_le_sum fun j _ => by
      nlinarith [sq_nonneg (v j + u j), hu j, hv j]
    _ = _ := by simp

/-- The mean-square displacement is genuinely integrable under a finite centre
law, with no extra moment input beyond the common coordinate budget. -/
theorem integrable_generalGaussian_displacement
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (u v : Ω → ι → ℝ) (hu : Measurable u) (hv : Measurable v) (M : ℝ)
    (hMu : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M)
    (hMv : ∀ᵐ a ∂μ, ∀ j, v a j ^ 2 ≤ M) :
    Integrable (fun a => ∑ j, (v a j - u a j) ^ 2) μ := by
  refine (integrable_const ((Fintype.card ι : ℝ) * (4 * M))).mono'
    (by fun_prop : Measurable (fun a => ∑ j, (v a j - u a j) ^ 2)).aestronglyMeasurable ?_
  filter_upwards [hMu, hMv] with a hau hav
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact generalGaussian_displacement_le (u a) (v a) M hau hav

/-- The true coupled squared-displacement expectations converge under the same
common coordinate budget used for entropy convergence. -/
theorem tendsto_generalGaussian_displacement
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : ℕ → Ω → ((ι → ℝ) × (ι → ℝ))) (u v : Ω → ι → ℝ)
    (hf : ∀ n, Measurable (f n)) (M : ℝ)
    (hM : ∀ n, ∀ᵐ a ∂μ, ∀ j, (f n a).1 j ^ 2 ≤ M ∧ (f n a).2 j ^ 2 ≤ M)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (u a, v a))) :
    Tendsto (fun n => ∫ a, ∑ j, ((f n a).2 j - (f n a).1 j) ^ 2 ∂μ)
      atTop (𝓝 (∫ a, ∑ j, (v a j - u a j) ^ 2 ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (Fintype.card ι : ℝ) * (4 * M))
  · intro n
    exact (by fun_prop : Measurable (fun a => ∑ j, ((f n a).2 j - (f n a).1 j) ^ 2)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [hM n] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact generalGaussian_displacement_le (f n a).1 (f n a).2 M
      (fun j => (ha j).1) (fun j => (ha j).2)
  · filter_upwards [hlim] with a ha
    have hc : Continuous (fun z : (ι → ℝ) × (ι → ℝ) => ∑ j, (z.2 j - z.1 j) ^ 2) := by fun_prop
    exact hc.continuousAt.tendsto.comp ha

end Vtlean.Finitary
