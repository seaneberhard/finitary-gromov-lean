import Vtlean.Finitary.GaussianIntrinsic

/-! # Intrinsic Gaussian density is the independent-sampling law -/
namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- A measure-preserving measurable equivalence transports densities by its inverse. -/
theorem map_withDensity_measurePreserving_equiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y)
    {μ : Measure X} {ν : Measure Y} (he : MeasurePreserving e μ ν) (f : X → ℝ≥0∞) :
    (μ.withDensity f).map e = ν.withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (hs.preimage e.measurable),
    withDensity_apply _ hs]
  simpa only [e.symm_apply_apply] using
    he.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun y => f (e.symm y)) s

variable {ι E α : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The intrinsic-volume density measure is the reconstructed coordinate law. -/
theorem orthonormalPMFGaussian_withDensity (b : OrthonormalBasis ι ℝ E)
    (p : PMF α) (hp : p.support.Finite) (u : α → E) :
    volume.withDensity (fun x => ENNReal.ofReal (orthonormalPMFGaussianDensity b p hp u x)) =
      (finitePMFGaussianMeasure p hp (fun a i => b.repr (u a) i)).map
        (fun x => ∑ i, x i • b i) := by
  classical
  let e := b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
  have he : MeasurePreserving e volume volume := orthonormal_coordinates_measurePreserving b
  have h := map_withDensity_measurePreserving_equiv e.symm he.symm
    (fun x => ENNReal.ofReal (finitePMFGaussianDensity p hp (fun a i => b.repr (u a) i) x))
  have hsum : (fun x : ι → ℝ => ∑ i, x i • b i) = e.symm := by
    funext x
    exact b.sum_repr_symm (WithLp.toLp 2 x)
  rw [hsum]
  exact h.symm

/-- The basis-independent intrinsic density describes addition of independent
standard Gaussian noise to a finite-PMF vector. -/
theorem orthonormalPMFGaussian_withDensity_independent
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (b : OrthonormalBasis ι ℝ E) (p : PMF α) (hp : p.support.Finite)
    (u : α → E) (hu : Measurable u) :
    volume.withDensity (fun x => ENNReal.ofReal (orthonormalPMFGaussianDensity b p hp u x)) =
      (p.toMeasure.prod (stdGaussian E)).map (fun z => z.2 + u z.1) := by
  rw [orthonormalPMFGaussian_withDensity]
  exact finitePMFGaussianMeasure_map_orthonormal b p hp u hu

/-- The intrinsic smoothed density defines a probability measure. -/
theorem isProbabilityMeasure_orthonormalPMFGaussian
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (b : OrthonormalBasis ι ℝ E) (p : PMF α) (hp : p.support.Finite)
    (u : α → E) (hu : Measurable u) :
    IsProbabilityMeasure (volume.withDensity
      (fun x => ENNReal.ofReal (orthonormalPMFGaussianDensity b p hp u x))) := by
  rw [orthonormalPMFGaussian_withDensity_independent b p hp u hu]
  exact Measure.isProbabilityMeasure_map (by fun_prop)

end Vtlean.Finitary
