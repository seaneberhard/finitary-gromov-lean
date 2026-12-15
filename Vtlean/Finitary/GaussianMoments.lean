import Vtlean.Finitary.GaussianKLDiv
import Vtlean.Finitary.GaussianCoordinates

/-! # Exact directional moments of finite Gaussian smoothing

Standard Gaussian noise preserves an affine directional mean and adds the
squared norm of its direction to the second moment. The formulas below use
the actual mixture measures and the actual finite-support PMF expectations.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped BigOperators RealInnerProductSpace

section Standard

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem integral_stdGaussian_inner_add (v a : E) :
    (∫ x, ⟪v, x + a⟫ ∂stdGaussian E) = ⟪v, a⟫ := by
  have hi : Integrable (fun x : E => ⟪v, x⟫) (stdGaussian E) :=
    IsGaussian.integrable_dual (stdGaussian E) (innerSL ℝ v)
  have hm : (∫ x : E, ⟪v, x⟫ ∂stdGaussian E) = 0 :=
    integral_strongDual_stdGaussian (innerSL ℝ v)
  simp_rw [inner_add_right]
  rw [integral_add hi (integrable_const ⟪v, a⟫), hm, integral_const]
  simp

theorem integral_stdGaussian_inner_add_sq (v a : E) :
    (∫ x, ⟪v, x + a⟫ ^ 2 ∂stdGaussian E) = ‖v‖ ^ 2 + ⟪v, a⟫ ^ 2 := by
  have hL : MemLp (fun x : E => ⟪v, x⟫) 2 (stdGaussian E) :=
    IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ v) 2 (by norm_num)
  have hm : (∫ x : E, ⟪v, x⟫ ∂stdGaussian E) = 0 :=
    integral_strongDual_stdGaussian (innerSL ℝ v)
  have hsq : (∫ x : E, ⟪v, x⟫ ^ 2 ∂stdGaussian E) = ‖v‖ ^ 2 := by
    have h := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id v v
    rw [covarianceBilin_stdGaussian] at h
    change ⟪v, v⟫ = _ at h
    simpa [integral_id_stdGaussian, ← pow_two, real_inner_self_eq_norm_sq] using h.symm
  have he : (fun x : E => ⟪v, x + a⟫ ^ 2) =
      fun x => ⟪v, x⟫ ^ 2 + (2 * ⟪v, a⟫) * ⟪v, x⟫ + ⟪v, a⟫ ^ 2 := by
    funext x
    rw [inner_add_right]
    ring
  have hi : Integrable (fun x : E => ⟪v, x⟫ ^ 2 + (2 * ⟪v, a⟫) * ⟪v, x⟫)
      (stdGaussian E) := hL.integrable_sq.add ((hL.integrable (by norm_num)).const_mul _)
  rw [he, integral_add hi (integrable_const (⟪v, a⟫ ^ 2)),
    integral_add hL.integrable_sq ((hL.integrable (by norm_num)).const_mul (2 * ⟪v, a⟫)),
    integral_const_mul, hsq, hm, integral_const]
  simp

end Standard

variable {ι Ω α : Type*} [Fintype ι] [Fintype Ω]

theorem integral_coordinateGaussianLaw_linearTest (u e c : ι → ℝ) :
    (∫ x, gaussianLinearTest e c x ∂Measure.pi (fun i => gaussianReal (u i) 1)) =
      gaussianLinearTest e c u := by
  rw [integral_coordinateGaussianLaw_add u (gaussianLinearTest e c)
    (continuous_gaussianLinearTest e c).aestronglyMeasurable]
  have h := integral_stdGaussian_inner_add (WithLp.toLp 2 e) (WithLp.toLp 2 (u - c))
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)] at h
  simpa [gaussianLinearTest, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Pi.sub_apply, Pi.add_apply, mul_comm, add_sub_assoc] using h

theorem integral_coordinateGaussianLaw_linearTest_sq (u e c : ι → ℝ) :
    (∫ x, gaussianLinearTest e c x ^ 2 ∂Measure.pi (fun i => gaussianReal (u i) 1)) =
      (∑ j, e j ^ 2) + gaussianLinearTest e c u ^ 2 := by
  rw [integral_coordinateGaussianLaw_add u (fun x => gaussianLinearTest e c x ^ 2)
    ((continuous_gaussianLinearTest e c).pow 2).aestronglyMeasurable]
  have h := integral_stdGaussian_inner_add_sq (WithLp.toLp 2 e) (WithLp.toLp 2 (u - c))
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)] at h
  simpa [gaussianLinearTest, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    EuclideanSpace.real_norm_sq_eq, Pi.sub_apply, Pi.add_apply,
    mul_comm, add_sub_assoc] using h

theorem integrable_coordinateGaussianDensity_mul_linearTest (u e c : ι → ℝ) :
    Integrable (fun x => coordinateGaussianDensity u x * gaussianLinearTest e c x) := by
  let := isProbabilityMeasure_gaussianMixtureMeasure (fun _ : Unit => (1 : ℝ))
    (fun _ => u) (by simp) (by simp)
  have h := integrable_gaussianMixtureDensity_mul_of_integrable
    (fun _ : Unit => (1 : ℝ)) (fun _ => u) (by simp) (by simp)
    (gaussianLinearTest e c)
    ((memLp_gaussianMixtureMeasure_linearTest (fun _ : Unit => (1 : ℝ))
      (fun _ => u) (by simp) (by simp) e c).integrable (by norm_num))
  simpa [gaussianMixtureDensity] using h

theorem integrable_coordinateGaussianDensity_mul_linearTest_sq (u e c : ι → ℝ) :
    Integrable (fun x => coordinateGaussianDensity u x * gaussianLinearTest e c x ^ 2) := by
  have h := integrable_gaussianMixtureDensity_mul_of_integrable
    (fun _ : Unit => (1 : ℝ)) (fun _ => u) (by simp) (by simp)
    (fun x => gaussianLinearTest e c x ^ 2)
    (memLp_gaussianMixtureMeasure_linearTest (fun _ : Unit => (1 : ℝ))
      (fun _ => u) (by simp) (by simp) e c).integrable_sq
  simpa [gaussianMixtureDensity] using h

theorem integral_gaussianMixtureMeasure_linearTest
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (e c : ι → ℝ) :
    (∫ x, gaussianLinearTest e c x ∂gaussianMixtureMeasure w u) =
      ∑ a, w a * gaussianLinearTest e c (u a) := by
  rw [integral_gaussianMixtureMeasure w u hw hs]
  simp_rw [gaussianMixtureDensity, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun a _ =>
    (integrable_coordinateGaussianDensity_mul_linearTest (u a) e c).const_mul (w a))]
  simp_rw [integral_const_mul, ← integral_coordinateGaussianLaw,
    integral_coordinateGaussianLaw_linearTest]

theorem integral_gaussianMixtureMeasure_linearTest_sq
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (e c : ι → ℝ) :
    (∫ x, gaussianLinearTest e c x ^ 2 ∂gaussianMixtureMeasure w u) =
      (∑ j, e j ^ 2) + ∑ a, w a * gaussianLinearTest e c (u a) ^ 2 := by
  rw [integral_gaussianMixtureMeasure w u hw hs]
  simp_rw [gaussianMixtureDensity, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun a _ =>
    (integrable_coordinateGaussianDensity_mul_linearTest_sq (u a) e c).const_mul (w a))]
  simp_rw [integral_const_mul, ← integral_coordinateGaussianLaw,
    integral_coordinateGaussianLaw_linearTest_sq, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]

section PMF

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem integral_finitePMFGaussianMeasure_linearTest
    (p : PMF α) (hp : p.support.Finite) (u : α → ι → ℝ) (e c : ι → ℝ) :
    (∫ x, gaussianLinearTest e c x ∂finitePMFGaussianMeasure p hp u) =
      ∫ a, gaussianLinearTest e c (u a) ∂p.toMeasure := by
  rw [integral_finitePMFGaussianMeasure p hp u _ (fun a _ =>
    integrable_coordinateGaussianDensity_mul_linearTest (u a) e c)]
  simp_rw [← integral_coordinateGaussianLaw, integral_coordinateGaussianLaw_linearTest]

theorem integral_finitePMFGaussianMeasure_linearTest_sq
    (p : PMF α) (hp : p.support.Finite) (u : α → ι → ℝ) (e c : ι → ℝ) :
    (∫ x, gaussianLinearTest e c x ^ 2 ∂finitePMFGaussianMeasure p hp u) =
      (∑ j, e j ^ 2) + ∫ a, gaussianLinearTest e c (u a) ^ 2 ∂p.toMeasure := by
  rw [integral_finitePMFGaussianMeasure p hp u _ (fun a _ =>
    integrable_coordinateGaussianDensity_mul_linearTest_sq (u a) e c)]
  simp_rw [← integral_coordinateGaussianLaw, integral_coordinateGaussianLaw_linearTest_sq]
  rw [integral_add (integrable_const _) (PMF.integrable_of_finite_support hp _), integral_const]
  simp

theorem finitePMFGaussianMeasure_klDiv_ne_top
    {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (hp : p.support.Finite) (u : α → ι → ℝ)
    (q : PMF β) (hq : q.support.Finite) (z : β → ι → ℝ) :
    InformationTheory.klDiv (finitePMFGaussianMeasure p hp u)
      (finitePMFGaussianMeasure q hq z) ≠ ⊤ :=
  gaussianMixture_klDiv_ne_top _ _ (fun _ => ENNReal.toReal_nonneg)
    (finitePMF_support_weights_sum p hp) _ _ (fun _ => ENNReal.toReal_nonneg)
    (finitePMF_support_weights_sum q hq)

/-- A common moment ceiling bounds the difference in means by the genuine
finite measure KL divergence of the two smoothed PMFs. -/
theorem finitePMFGaussianMeasure_linearTest_mean_bound_klDiv
    {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (hp : p.support.Finite) (u : α → ι → ℝ)
    (q : PMF β) (hq : q.support.Finite) (z : β → ι → ℝ) (e c : ι → ℝ) (M : ℝ)
    (hpM : (∫ x, gaussianLinearTest e c x ^ 2 ∂finitePMFGaussianMeasure p hp u) ≤ M)
    (hqM : (∫ x, gaussianLinearTest e c x ^ 2 ∂finitePMFGaussianMeasure q hq z) ≤ M) :
    ((∫ x, gaussianLinearTest e c x ∂finitePMFGaussianMeasure p hp u) -
      ∫ x, gaussianLinearTest e c x ∂finitePMFGaussianMeasure q hq z) ^ 2 ≤
        2 * M * (InformationTheory.klDiv (finitePMFGaussianMeasure p hp u)
          (finitePMFGaussianMeasure q hq z)).toReal := by
  have h := gaussianMixtureRelativeEntropy_linearTest_mean_bound
    (fun a : hp.toFinset => (p a.val).toReal) (fun a => u a.val)
    (fun _ => ENNReal.toReal_nonneg) (finitePMF_support_weights_sum p hp)
    (fun a : hq.toFinset => (q a.val).toReal) (fun a => z a.val)
    (fun _ => ENNReal.toReal_nonneg) (finitePMF_support_weights_sum q hq)
    e c M hpM hqM
  rw [gaussianMixtureRelativeEntropy_eq_klDiv_toReal _ _
    (fun _ => ENNReal.toReal_nonneg) (finitePMF_support_weights_sum p hp) _ _
    (fun _ => ENNReal.toReal_nonneg) (finitePMF_support_weights_sum q hq)] at h
  exact h

end PMF

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem orthonormal_gaussianLinearTest (b : OrthonormalBasis ι ℝ E) (v c x : E) :
    gaussianLinearTest (fun j => b.repr v j) (fun j => b.repr c j)
      (fun j => b.repr x j) = ⟪v, x - c⟫ := by
  rw [← b.repr.inner_map_map]
  simp [gaussianLinearTest, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    map_sub, PiLp.sub_apply, mul_comm]

theorem integral_finitePMFGaussianMeasure_orthonormal_linearTest
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (b : OrthonormalBasis ι ℝ E) (p : PMF α) (hp : p.support.Finite)
    (u : α → E) (v c : E) :
    (∫ x, gaussianLinearTest (fun j => b.repr v j) (fun j => b.repr c j) x
      ∂finitePMFGaussianMeasure p hp (fun a j => b.repr (u a) j)) =
      ∫ a, ⟪v, u a - c⟫ ∂p.toMeasure := by
  rw [integral_finitePMFGaussianMeasure_linearTest]
  simp_rw [orthonormal_gaussianLinearTest]

theorem integral_finitePMFGaussianMeasure_orthonormal_linearTest_sq
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (b : OrthonormalBasis ι ℝ E) (p : PMF α) (hp : p.support.Finite)
    (u : α → E) (v c : E) :
    (∫ x, gaussianLinearTest (fun j => b.repr v j) (fun j => b.repr c j) x ^ 2
      ∂finitePMFGaussianMeasure p hp (fun a j => b.repr (u a) j)) =
      ‖v‖ ^ 2 + ∫ a, ⟪v, u a - c⟫ ^ 2 ∂p.toMeasure := by
  rw [integral_finitePMFGaussianMeasure_linearTest_sq]
  simp_rw [orthonormal_gaussianLinearTest]
  rw [← EuclideanSpace.real_norm_sq_eq (b.repr v), b.repr.norm_map]

end Hilbert

end Vtlean.Finitary
