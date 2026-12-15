import Vtlean.Finitary.GaussianKLDiv
import Vtlean.Finitary.GaussianEntropyContinuity

/-! # Conditional information for finite Gaussian branch laws

Flattening the genuine branch weights gives the unconditional smoothed law.
The weighted average of measure KL divergences equals the entropy difference.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι B Ω : Type*} [Fintype ι] [Fintype B] [Fintype Ω]

noncomputable def gaussianBranchWeights (r : B → ℝ) (w : B → Ω → ℝ) (z : B × Ω) : ℝ :=
  r z.1 * w z.1 z.2

def gaussianBranchCentres (u : B → Ω → ι → ℝ) (z : B × Ω) : ι → ℝ := u z.1 z.2

theorem gaussianBranchWeights_sum (r : B → ℝ) (w : B → Ω → ℝ)
    (hr : ∑ s, r s = 1) (hw : ∀ s, ∑ a, w s a = 1) :
    ∑ z, gaussianBranchWeights r w z = 1 := by
  simp only [gaussianBranchWeights, Fintype.sum_prod_type, ← Finset.mul_sum, hw, mul_one, hr]

theorem gaussianBranchDensity_eq (r : B → ℝ) (w : B → Ω → ℝ) (u : B → Ω → ι → ℝ)
    (x : ι → ℝ) :
    gaussianMixtureDensity (gaussianBranchWeights r w) (gaussianBranchCentres u) x =
      ∑ s, r s * gaussianMixtureDensity (w s) (u s) x := by
  simp only [gaussianMixtureDensity, gaussianBranchWeights, gaussianBranchCentres,
    Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- Average divergence of the conditional smoothed laws from their actual
unconditional law. Its measure-KL interpretation is proved below. -/
noncomputable def gaussianBranchInformation (r : B → ℝ) (w : B → Ω → ℝ)
    (u : B → Ω → ι → ℝ) : ℝ :=
  ∑ s, r s * gaussianMixtureRelativeEntropy (w s) (u s)
    (gaussianBranchWeights r w) (gaussianBranchCentres u)

theorem gaussianBranchInformation_eq_average_klDiv
    (r : B → ℝ) (w : B → Ω → ℝ) (u : B → Ω → ι → ℝ)
    (hr0 : ∀ s, 0 ≤ r s) (hr : ∑ s, r s = 1)
    (hw0 : ∀ s a, 0 ≤ w s a) (hw : ∀ s, ∑ a, w s a = 1) :
    gaussianBranchInformation r w u =
      ∑ s, r s * (InformationTheory.klDiv (gaussianMixtureMeasure (w s) (u s))
        (gaussianMixtureMeasure (gaussianBranchWeights r w) (gaussianBranchCentres u))).toReal := by
  unfold gaussianBranchInformation
  apply Finset.sum_congr rfl
  intro s _
  rw [gaussianMixtureRelativeEntropy_eq_klDiv_toReal (w s) (u s) (hw0 s) (hw s)
    (gaussianBranchWeights r w) (gaussianBranchCentres u)
    (fun z => mul_nonneg (hr0 z.1) (hw0 z.1 z.2)) (gaussianBranchWeights_sum r w hr hw)]

theorem gaussianBranchInformation_nonneg
    (r : B → ℝ) (w : B → Ω → ℝ) (u : B → Ω → ι → ℝ)
    (hr0 : ∀ s, 0 ≤ r s) (hr : ∑ s, r s = 1)
    (hw0 : ∀ s a, 0 ≤ w s a) (hw : ∀ s, ∑ a, w s a = 1) :
    0 ≤ gaussianBranchInformation r w u := by
  apply Finset.sum_nonneg
  intro s _
  exact mul_nonneg (hr0 s) (gaussianMixtureRelativeEntropy_nonneg (w s) (u s) (hw0 s) (hw s)
    _ _ (fun z => mul_nonneg (hr0 z.1) (hw0 z.1 z.2)) (gaussianBranchWeights_sum r w hr hw))

/-- The information of the Gaussian image is its unconditional entropy minus
its genuine average branch entropy, with all integrals justified. -/
theorem gaussianBranchInformation_eq_entropy_sub
    (r : B → ℝ) (w : B → Ω → ℝ) (u : B → Ω → ι → ℝ)
    (hr0 : ∀ s, 0 ≤ r s) (hr : ∑ s, r s = 1)
    (hw0 : ∀ s a, 0 ≤ w s a) (hw : ∀ s, ∑ a, w s a = 1) :
    gaussianBranchInformation r w u =
      gaussianMixtureEntropy (gaussianBranchWeights r w) (gaussianBranchCentres u) -
        ∑ s, r s * gaussianMixtureEntropy (w s) (u s) := by
  let q := gaussianBranchWeights r w
  let v := gaussianBranchCentres u
  have hq0 : ∀ z, 0 ≤ q z := fun z => mul_nonneg (hr0 z.1) (hw0 z.1 z.2)
  have hq : ∑ z, q z = 1 := gaussianBranchWeights_sum r w hr hw
  have hcross (s) : Integrable (fun x => gaussianMixtureDensity (w s) (u s) x *
      Real.log (gaussianMixtureDensity q v x)) :=
    integrable_gaussianMixtureDensity_mul_log_mixture (w s) (u s) (hw0 s) (hw s) q v hq0 hq
  have heq : (∑ s, r s * ∫ x, gaussianMixtureDensity (w s) (u s) x *
      Real.log (gaussianMixtureDensity q v x)) =
      ∫ x, gaussianMixtureDensity q v x * Real.log (gaussianMixtureDensity q v x) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun s _ => (hcross s).const_mul (r s))]
    congr 1
    funext x
    change (∑ s, r s * (gaussianMixtureDensity (w s) (u s) x *
      Real.log (gaussianMixtureDensity q v x))) = _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    exact congrArg (fun y => y * Real.log (gaussianMixtureDensity q v x))
      (gaussianBranchDensity_eq r w u x).symm
  have hrel (s) : gaussianMixtureRelativeEntropy (w s) (u s) q v =
      -(∫ x, gaussianMixtureDensity (w s) (u s) x * Real.log (gaussianMixtureDensity q v x)) -
        gaussianMixtureEntropy (w s) (u s) :=
    gaussianMixtureRelativeEntropy_eq_crossEntropy_sub (w s) (u s) (hw0 s) (hw s) q v hq0 hq
  change (∑ s, r s * gaussianMixtureRelativeEntropy (w s) (u s) q v) = _
  simp_rw [hrel, mul_sub, mul_neg]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, heq]
  rfl

/-- A common directional second-moment ceiling bounds the weighted squared
conditional mean differences by the actual image information. -/
theorem gaussianBranchInformation_mean_bound
    (r : B → ℝ) (w : B → Ω → ℝ) (u : B → Ω → ι → ℝ)
    (hr0 : ∀ s, 0 ≤ r s) (hr : ∑ s, r s = 1)
    (hw0 : ∀ s a, 0 ≤ w s a) (hw : ∀ s, ∑ a, w s a = 1)
    (e c : B → ι → ℝ) (M : ℝ)
    (hpM : ∀ s, (∫ x, gaussianLinearTest (e s) (c s) x ^ 2 ∂gaussianMixtureMeasure (w s) (u s)) ≤ M)
    (hqM : ∀ s, (∫ x, gaussianLinearTest (e s) (c s) x ^ 2
      ∂gaussianMixtureMeasure (gaussianBranchWeights r w) (gaussianBranchCentres u)) ≤ M) :
    (∑ s, r s * ((∫ x, gaussianLinearTest (e s) (c s) x ∂gaussianMixtureMeasure (w s) (u s)) -
      ∫ x, gaussianLinearTest (e s) (c s) x
        ∂gaussianMixtureMeasure (gaussianBranchWeights r w) (gaussianBranchCentres u)) ^ 2) ≤
      2 * M * gaussianBranchInformation r w u := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (gaussianMixtureRelativeEntropy_linearTest_mean_bound
      (w s) (u s) (hw0 s) (hw s)
      (gaussianBranchWeights r w) (gaussianBranchCentres u)
      (fun z => mul_nonneg (hr0 z.1) (hw0 z.1 z.2)) (gaussianBranchWeights_sum r w hr hw)
      (e s) (c s) M (hpM s) (hqM s)) (hr0 s))
  refine h.trans_eq ?_
  unfold gaussianBranchInformation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Coupling each branch to a proxy vector gives a proved entropy-increment
estimate. The proxy entropies remain explicit until an affine isometry is
constructed; no invariance or transport implication is assumed. -/
theorem gaussianBranchInformation_transport_entropy
    (r : B → ℝ) (w : B → Ω → ℝ) (u z : B → Ω → ι → ℝ)
    (hr0 : ∀ s, 0 ≤ r s) (hr : ∑ s, r s = 1)
    (hw0 : ∀ s a, 0 ≤ w s a) (hw : ∀ s, ∑ a, w s a = 1) :
    gaussianMixtureEntropy (gaussianBranchWeights r w) (gaussianBranchCentres u) -
      ∑ s, r s * gaussianMixtureEntropy (w s) (z s) ≥
        gaussianBranchInformation r w u - Real.sqrt (Fintype.card ι) *
          ∑ s, r s * Real.sqrt (∑ a, w s a * ∑ j, (z s a j - u s a j) ^ 2) := by
  have hbranch (s) : gaussianMixtureEntropy (w s) (z s) -
      Real.sqrt (Fintype.card ι) * Real.sqrt (∑ a, w s a * ∑ j, (z s a j - u s a j) ^ 2) ≤
      gaussianMixtureEntropy (w s) (u s) := by
    have h := (le_abs_self (gaussianMixtureEntropy (w s) (z s) -
      gaussianMixtureEntropy (w s) (u s))).trans
      (abs_gaussianMixtureEntropy_sub_le (w s) (u s) (z s) (hw0 s) (hw s))
    nlinarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (hbranch s) (hr0 s))
  simp_rw [mul_sub, Finset.sum_sub_distrib] at h
  have heq : (∑ s, r s * (Real.sqrt (Fintype.card ι) *
      Real.sqrt (∑ a, w s a * ∑ j, (z s a j - u s a j) ^ 2))) =
      Real.sqrt (Fintype.card ι) *
        ∑ s, r s * Real.sqrt (∑ a, w s a * ∑ j, (z s a j - u s a j) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [heq] at h
  rw [gaussianBranchInformation_eq_entropy_sub r w u hr0 hr hw0 hw]
  linarith

end Vtlean.Finitary
