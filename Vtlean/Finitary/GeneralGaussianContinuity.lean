import Vtlean.Finitary.GeneralGaussianFiniteApproximation
import Vtlean.Finitary.GeneralGaussianEntropyIntrinsic

/-! # Sharp Gaussian entropy continuity for general bounded laws

Actual coupled simple approximations and the common Gaussian entropy envelope
extend the established finite-PMF bound to arbitrary probability spaces.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- The sharp mean-square displacement bound for arbitrary coupled measurable
centres with an almost-everywhere common coordinate budget. -/
theorem abs_generalGaussianEntropy_sub_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → ι → ℝ) (hu : Measurable u) (hv : Measurable v)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hMu : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M)
    (hMv : ∀ᵐ a ∂μ, ∀ j, v a j ^ 2 ≤ M) :
    |generalGaussianEntropy μ v - generalGaussianEntropy μ u| ≤
      Real.sqrt (∫ a, ∑ j, (v a j - u a j) ^ 2 ∂μ) * Real.sqrt (Fintype.card ι) := by
  obtain ⟨f, hbudget, hlim⟩ :=
    exists_generalGaussian_coupled_simple_approximation μ u v hu hv M hM0 hMu hMv
  have hfu (n : ℕ) : Measurable (fun a => (f n a).1) :=
    measurable_fst.comp (f n).measurable
  have hfv (n : ℕ) : Measurable (fun a => (f n a).2) :=
    measurable_snd.comp (f n).measurable
  have hlu : ∀ᵐ a ∂μ, Tendsto (fun n => (f n a).1) atTop (𝓝 (u a)) :=
    hlim.mono fun a ha => (continuous_fst.tendsto (u a, v a)).comp ha
  have hlv : ∀ᵐ a ∂μ, Tendsto (fun n => (f n a).2) atTop (𝓝 (v a)) :=
    hlim.mono fun a ha => (continuous_snd.tendsto (u a, v a)).comp ha
  have heu := tendsto_generalGaussianEntropy μ (fun n a => (f n a).1) u hfu M hM0
    (fun n => Filter.Eventually.of_forall fun a j => (hbudget n a j).1) hlu
  have hev := tendsto_generalGaussianEntropy μ (fun n a => (f n a).2) v hfv M hM0
    (fun n => Filter.Eventually.of_forall fun a j => (hbudget n a j).2) hlv
  have hdisp := tendsto_generalGaussian_displacement μ (fun n a => f n a) u v
    (fun n => (f n).measurable) M
    (fun n => Filter.Eventually.of_forall fun a => hbudget n a) hlim
  have hleft := (hev.sub heu).abs
  have hright := ((Real.continuous_sqrt.tendsto _).comp hdisp).mul
    (tendsto_const_nhds (x := Real.sqrt (Fintype.card ι)))
  exact le_of_tendsto_of_tendsto' hleft hright
    (fun n => abs_generalGaussianEntropy_simple_sub_le μ (f n))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The manuscript's continuity bound for actual independent Gaussian smoothing
and intrinsic Hilbert-space volume, with genuine mean-square displacement. -/
theorem abs_orthonormalGeneralGaussianEntropy_sub_le
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → E) (hu : Measurable u) (hv : Measurable v)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hMu : ∀ᵐ a ∂μ, ‖u a‖ ^ 2 ≤ M) (hMv : ∀ᵐ a ∂μ, ‖v a‖ ^ 2 ≤ M) :
    |orthonormalGeneralGaussianEntropy b μ v - orthonormalGeneralGaussianEntropy b μ u| ≤
      Real.sqrt (∫ a, ‖v a - u a‖ ^ 2 ∂μ) * Real.sqrt (Module.finrank ℝ E) := by
  rw [orthonormalGeneralGaussianEntropy_eq, orthonormalGeneralGaussianEntropy_eq]
  have h := abs_generalGaussianEntropy_sub_le μ
    (fun a j => b.repr (u a) j) (fun a j => b.repr (v a) j)
    (by fun_prop) (by fun_prop) M hM0
    (orthonormal_generalGaussian_coord_budget b μ u M hMu)
    (orthonormal_generalGaussian_coord_budget b μ v M hMv)
  simpa only [orthonormal_coordinates_sq_distance, Module.finrank_eq_card_basis b.toBasis] using h

/-- The same sharp intrinsic inequality requires only ordinary almost-everywhere
boundedness of the two coupled vectors; its bound does not contain those radii. -/
theorem abs_orthonormalGeneralGaussianEntropy_sub_le_of_bounded
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → E) (hu : Measurable u) (hv : Measurable v)
    (B C : ℝ) (hB : ∀ᵐ a ∂μ, ‖u a‖ ≤ B) (hC : ∀ᵐ a ∂μ, ‖v a‖ ≤ C) :
    |orthonormalGeneralGaussianEntropy b μ v - orthonormalGeneralGaussianEntropy b μ u| ≤
      Real.sqrt (∫ a, ‖v a - u a‖ ^ 2 ∂μ) * Real.sqrt (Module.finrank ℝ E) := by
  apply abs_orthonormalGeneralGaussianEntropy_sub_le b μ u v hu hv (B ^ 2 + C ^ 2)
    (add_nonneg (sq_nonneg B) (sq_nonneg C))
  · filter_upwards [hB] with a ha
    exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans (le_add_of_nonneg_right (sq_nonneg C))
  · filter_upwards [hC] with a ha
    exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans (le_add_of_nonneg_left (sq_nonneg B))

end Vtlean.Finitary
