import Vtlean.Finitary.GeneralGaussianLaw
import Vtlean.Finitary.GaussianDensityLaw

/-! # Basis-independent Gaussian smoothing for general random vectors -/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι κ E Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The general smoothing density with respect to intrinsic Hilbert-space volume. -/
noncomputable def orthonormalGeneralGaussianDensity (b : OrthonormalBasis ι ℝ E)
    (μ : Measure Ω) (u : Ω → E) (x : E) : ℝ :=
  generalGaussianDensity μ (fun a i => b.repr (u a) i) (fun i => b.repr x i)

/-- The intrinsic kernel formula has no reference to the chosen orthonormal basis. -/
theorem orthonormalGeneralGaussianDensity_eq_integral_exp
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) (u : Ω → E) (x : E) :
    orthonormalGeneralGaussianDensity b μ u x =
      ∫ a, Real.exp ((Module.finrank ℝ E : ℝ) * Real.log (Real.sqrt (2 * Real.pi))⁻¹ -
        ‖x - u a‖ ^ 2 / 2) ∂μ := by
  unfold orthonormalGeneralGaussianDensity generalGaussianDensity
  simp_rw [coordinateGaussianDensity_orthonormal_eq_exp b]

/-- Arbitrary-law densities agree pointwise in any two orthonormal bases. -/
theorem orthonormalGeneralGaussianDensity_basis_independent
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E)
    (μ : Measure Ω) (u : Ω → E) (x : E) :
    orthonormalGeneralGaussianDensity b μ u x = orthonormalGeneralGaussianDensity c μ u x := by
  rw [orthonormalGeneralGaussianDensity_eq_integral_exp,
    orthonormalGeneralGaussianDensity_eq_integral_exp]

variable [MeasurableSpace E] [BorelSpace E]

/-- Intrinsic smoothing has a positive density at every point. -/
theorem orthonormalGeneralGaussianDensity_pos
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) (x : E) :
    0 < orthonormalGeneralGaussianDensity b μ u x :=
  generalGaussianDensity_pos μ _ (by fun_prop) _

/-- The intrinsic density is continuous even for unbounded measurable centres. -/
theorem continuous_orthonormalGeneralGaussianDensity
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsFiniteMeasure μ]
    (u : Ω → E) (hu : Measurable u) :
    Continuous (orthonormalGeneralGaussianDensity b μ u) :=
  (continuous_generalGaussianDensity μ _ (by fun_prop)).comp (by fun_prop)

variable [FiniteDimensional ℝ E]

/-- Intrinsic volume preserves integrability of the actual general-law density. -/
theorem integrable_orthonormalGeneralGaussianDensity
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsFiniteMeasure μ]
    (u : Ω → E) (hu : Measurable u) :
    Integrable (orthonormalGeneralGaussianDensity b μ u) :=
  (orthonormal_coordinates_measurePreserving b).integrable_comp_of_integrable
    (integrable_generalGaussianDensity μ _ (by fun_prop))

/-- The intrinsic density integrates to one. -/
theorem integral_orthonormalGeneralGaussianDensity
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) :
    (∫ x, orthonormalGeneralGaussianDensity b μ u x) = 1 := by
  unfold orthonormalGeneralGaussianDensity
  rw [integral_orthonormal_coordinates]
  exact integral_generalGaussianDensity μ _ (by fun_prop)

/-- Density transport holds for arbitrary centre laws, without finite support. -/
theorem orthonormalGeneralGaussian_withDensity
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) (u : Ω → E) :
    volume.withDensity (fun x => ENNReal.ofReal (orthonormalGeneralGaussianDensity b μ u x)) =
      (generalGaussianMeasure μ (fun a i => b.repr (u a) i)).map
        (fun x => ∑ i, x i • b i) := by
  classical
  let e := b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
  have he : MeasurePreserving e volume volume := orthonormal_coordinates_measurePreserving b
  have h := map_withDensity_measurePreserving_equiv e.symm he.symm
    (fun x => ENNReal.ofReal (generalGaussianDensity μ (fun a i => b.repr (u a) i) x))
  have hsum : (fun x : ι → ℝ => ∑ i, x i • b i) = e.symm := by
    funext x
    exact b.sum_repr_symm (WithLp.toLp 2 x)
  rw [hsum]
  exact h.symm

/-- Reconstruction of general smoothing is addition of actual independent standard noise. -/
theorem generalGaussianMeasure_map_orthonormal
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) :
    (generalGaussianMeasure μ (fun a i => b.repr (u a) i)).map
      (fun x => ∑ i, x i • b i) =
    (μ.prod (stdGaussian E)).map (fun z => z.2 + u z.1) := by
  classical
  let B : (ι → ℝ) → E := fun x => ∑ i, x i • b i
  have hB : Measurable B := by unfold B; fun_prop
  have hc : Measurable (fun a i => b.repr (u a) i) := by fun_prop
  rw [generalGaussianMeasure_eq_map_independent μ _ hc,
    stdGaussian_eq_map_pi_orthonormalBasis b]
  change (Measure.map (fun z : Ω × (ι → ℝ) => z.2 + fun i => b.repr (u z.1) i)
    (μ.prod (Measure.pi (fun _ : ι => gaussianReal 0 1)))).map B = _
  have hm := Measure.map_prod_map μ
    (Measure.pi (fun _ : ι => gaussianReal 0 1)) measurable_id hB
  rw [Measure.map_id] at hm
  have hT : Measurable (fun z : Ω × E => z.2 + u z.1) := by fun_prop
  rw [hm, Measure.map_map hB (by fun_prop),
    Measure.map_map hT (measurable_id.prodMap hB)]
  congr 1
  funext z
  simp only [Function.comp_apply, B, Pi.add_apply,
    add_smul, Finset.sum_add_distrib, b.sum_repr]
  rfl

/-- The intrinsic-volume density is the law of the actual smoothed random vector. -/
theorem orthonormalGeneralGaussian_withDensity_independent
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) :
    volume.withDensity (fun x => ENNReal.ofReal (orthonormalGeneralGaussianDensity b μ u x)) =
      (μ.prod (stdGaussian E)).map (fun z => z.2 + u z.1) := by
  rw [orthonormalGeneralGaussian_withDensity]
  exact generalGaussianMeasure_map_orthonormal b μ u hu

/-- The intrinsic smoothing measure is a probability measure. -/
theorem isProbabilityMeasure_orthonormalGeneralGaussian
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) :
    IsProbabilityMeasure (volume.withDensity
      (fun x => ENNReal.ofReal (orthonormalGeneralGaussianDensity b μ u x))) := by
  rw [orthonormalGeneralGaussian_withDensity_independent b μ u hu]
  exact Measure.isProbabilityMeasure_map (by fun_prop)

end Vtlean.Finitary
