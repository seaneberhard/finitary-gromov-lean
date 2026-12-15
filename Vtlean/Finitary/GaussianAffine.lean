import Vtlean.Finitary.GaussianDensityLaw

/-! # Affine orthogonal invariance of finite-PMF Gaussian smoothing

The actual smoothed density and its volume law are transported by an affine
isometry. The entropy equality follows by volume-preserving change of variables.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι E α : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The measurable equivalence underlying an affine orthogonal map. -/
noncomputable def gaussianAffineEquiv (T : E ≃ₗᵢ[ℝ] E) (a : E) : E ≃ᵐ E :=
  T.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addRight a)

omit [FiniteDimensional ℝ E] in
theorem gaussianAffineEquiv_apply (T : E ≃ₗᵢ[ℝ] E) (a x : E) :
    gaussianAffineEquiv T a x = T x + a := rfl

theorem gaussianAffineEquiv_measurePreserving (T : E ≃ₗᵢ[ℝ] E) (a : E) :
    MeasurePreserving (gaussianAffineEquiv T a) volume volume :=
  (measurePreserving_add_right volume a).comp T.measurePreserving

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Affine orthogonal maps preserve the pointwise unit Gaussian kernel. -/
theorem coordinateGaussianDensity_orthonormal_affine
    (b : OrthonormalBasis ι ℝ E) (T : E ≃ₗᵢ[ℝ] E) (a u x : E) :
    coordinateGaussianDensity (fun i => b.repr (T u + a) i)
      (fun i => b.repr (T x + a) i) =
      coordinateGaussianDensity (fun i => b.repr u i) (fun i => b.repr x i) := by
  rw [coordinateGaussianDensity_orthonormal_eq_exp,
    coordinateGaussianDensity_orthonormal_eq_exp]
  congr 2
  rw [add_sub_add_right_eq_sub, ← map_sub, T.norm_map]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The transformed mixture has exactly the transported intrinsic density. -/
theorem orthonormalPMFGaussianDensity_affine
    (b : OrthonormalBasis ι ℝ E) (p : PMF α) (hp : p.support.Finite)
    (u : α → E) (T : E ≃ₗᵢ[ℝ] E) (a x : E) :
    orthonormalPMFGaussianDensity b p hp (fun z => T (u z) + a) (T x + a) =
      orthonormalPMFGaussianDensity b p hp u x := by
  classical
  unfold orthonormalPMFGaussianDensity
  simp only [finitePMFGaussianDensity_eq_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [coordinateGaussianDensity_orthonormal_affine]

/-- The actual intrinsic-volume smoothing law is pushed forward by the same
affine isometry, with no additional sampling or support assumptions. -/
theorem orthonormalPMFGaussian_withDensity_affine
    (b : OrthonormalBasis ι ℝ E) (p : PMF α) (hp : p.support.Finite)
    (u : α → E) (T : E ≃ₗᵢ[ℝ] E) (a : E) :
    (volume.withDensity (fun x => ENNReal.ofReal
      (orthonormalPMFGaussianDensity b p hp u x))).map (gaussianAffineEquiv T a) =
      volume.withDensity (fun x => ENNReal.ofReal
        (orthonormalPMFGaussianDensity b p hp (fun z => T (u z) + a) x)) := by
  rw [map_withDensity_measurePreserving_equiv _ (gaussianAffineEquiv_measurePreserving T a)]
  congr 1
  funext x
  have h := orthonormalPMFGaussianDensity_affine b p hp u T a
    ((gaussianAffineEquiv T a).symm x)
  rw [← gaussianAffineEquiv_apply, MeasurableEquiv.apply_symm_apply] at h
  rw [h]

/-- Intrinsic-volume differential entropy is invariant under affine orthogonal
maps, including dimension zero. -/
theorem orthonormalPMFGaussian_entropy_affine
    (b : OrthonormalBasis ι ℝ E) (p : PMF α) (hp : p.support.Finite)
    (u : α → E) (T : E ≃ₗᵢ[ℝ] E) (a : E) :
    -(∫ x : E, orthonormalPMFGaussianDensity b p hp (fun z => T (u z) + a) x *
      Real.log (orthonormalPMFGaussianDensity b p hp (fun z => T (u z) + a) x)) =
      -(∫ x : E, orthonormalPMFGaussianDensity b p hp u x *
        Real.log (orthonormalPMFGaussianDensity b p hp u x)) := by
  have h := (gaussianAffineEquiv_measurePreserving T a).integral_comp
    (gaussianAffineEquiv T a).measurableEmbedding (fun x =>
      orthonormalPMFGaussianDensity b p hp (fun z => T (u z) + a) x *
        Real.log (orthonormalPMFGaussianDensity b p hp (fun z => T (u z) + a) x))
  simp only [gaussianAffineEquiv_apply, orthonormalPMFGaussianDensity_affine] at h
  exact congrArg Neg.neg h.symm

/-- The coordinate entropy used in the walk information identity has the same
affine orthogonal invariance. -/
theorem finitePMFGaussianEntropy_orthonormal_affine
    (b : OrthonormalBasis ι ℝ E) (p : PMF α) (hp : p.support.Finite)
    (u : α → E) (T : E ≃ₗᵢ[ℝ] E) (a : E) :
    finitePMFGaussianEntropy p hp (fun z i => b.repr (T (u z) + a) i) =
      finitePMFGaussianEntropy p hp (fun z i => b.repr (u z) i) := by
  rw [← orthonormalPMFGaussian_entropy_eq, ← orthonormalPMFGaussian_entropy_eq]
  exact orthonormalPMFGaussian_entropy_affine b p hp u T a

end Vtlean.Finitary
