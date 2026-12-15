import Vtlean.Finitary.GaussianVariance

/-! # Covering references with a free Gaussian variance

A mixture of wider Gaussians at the covering centres bounds the entropy of
the original unit-noise mixture. The reference mixture is normalized here.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω Κ : Type*} [Fintype ι] [Fintype Ω] [Fintype Κ]

noncomputable def gaussianVarianceMixtureDensity (s : NNReal)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ b, q b * coordinateVarianceGaussianDensity s (v b) x

theorem continuous_gaussianVarianceMixtureDensity (s : NNReal)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) :
    Continuous (gaussianVarianceMixtureDensity s q v) := by
  apply continuous_finsetSum
  intro b _
  exact continuous_const.mul (continuous_coordinateVarianceGaussianDensity s (v b))

theorem integrable_gaussianVarianceMixtureDensity (s : NNReal)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) :
    Integrable (gaussianVarianceMixtureDensity s q v) :=
  integrable_finsetSum _ (fun b _ =>
    (integrable_coordinateVarianceGaussianDensity s (v b)).const_mul _)

theorem integral_gaussianVarianceMixtureDensity (s : NNReal) (hs0 : s ≠ 0)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) :
    ∫ x, gaussianVarianceMixtureDensity s q v x = ∑ b, q b := by
  unfold gaussianVarianceMixtureDensity
  rw [integral_finsetSum _ (fun b _ =>
    (integrable_coordinateVarianceGaussianDensity s (v b)).const_mul _)]
  simp [integral_const_mul, integral_coordinateVarianceGaussianDensity s hs0]

theorem gaussianVarianceMixtureDensity_pos (s : NNReal) (hs0 : s ≠ 0)
    (q : Κ → ℝ) (v : Κ → ι → ℝ)
    (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) (x : ι → ℝ) :
    0 < gaussianVarianceMixtureDensity s q v x := by
  have hex : ∃ b, 0 < q b := by
    by_contra! h
    have hz : ∑ b, q b = 0 := Finset.sum_eq_zero (fun b _ => le_antisymm (h b) (hq b))
    linarith
  obtain ⟨b, hb⟩ := hex
  apply Finset.sum_pos'
  · intro a _
    exact mul_nonneg (hq a) (coordinateVarianceGaussianDensity_pos s hs0 _ _).le
  · exact ⟨b, Finset.mem_univ b, mul_pos hb (coordinateVarianceGaussianDensity_pos s hs0 _ _)⟩

theorem gaussianVarianceMixtureDensity_le_ceiling (s : NNReal) (hs0 : s ≠ 0)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) (x : ι → ℝ) :
    gaussianVarianceMixtureDensity s q v x ≤
      (Real.sqrt (2 * Real.pi * s))⁻¹ ^ Fintype.card ι := by
  calc
    _ ≤ ∑ b, q b * (Real.sqrt (2 * Real.pi * s))⁻¹ ^ Fintype.card ι :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left
        (coordinateVarianceGaussianDensity_le_ceiling s hs0 (v b) x) (hq b))
    _ = _ := by rw [← Finset.sum_mul, ht, one_mul]

/-- Log densities of any finite Gaussian mixture are integrable under any other. -/
theorem integrable_log_gaussianVarianceMixtureDensity_cross (s : NNReal) (hs0 : s ≠ 0) (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    Integrable (fun x => Real.log (gaussianVarianceMixtureDensity s q v x)) (gaussianMixtureMeasure w u) := by
  have := isProbabilityMeasure_gaussianMixtureMeasure w u hw hs
  have hex : ∃ a, 0 < q a := by
    by_contra! h
    have hz : ∑ a, q a = 0 := Finset.sum_eq_zero (fun a _ => le_antisymm (h a) (hq a))
    linarith
  obtain ⟨a, ha⟩ := hex
  let C : ℝ := (Real.sqrt (2 * Real.pi * s))⁻¹ ^ Fintype.card ι
  have hl : Integrable (fun x => Real.log (q a) + Real.log (coordinateVarianceGaussianDensity s (v a) x))
      (gaussianMixtureMeasure w u) :=
    (integrable_const _).add (integrable_log_coordinateVarianceGaussianDensity s hs0 w u hw hs (v a))
  apply (hl.abs.add (integrable_const |Real.log C|)).mono'
    (((continuous_gaussianVarianceMixtureDensity s q v).log
      (fun x => (gaussianVarianceMixtureDensity_pos s hs0 q v hq ht x).ne')).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  have hlo : Real.log (q a) + Real.log (coordinateVarianceGaussianDensity s (v a) x) ≤
      Real.log (gaussianVarianceMixtureDensity s q v x) := by
    rw [← Real.log_mul ha.ne' (coordinateVarianceGaussianDensity_pos s hs0 _ _).ne']
    apply Real.log_le_log (mul_pos ha (coordinateVarianceGaussianDensity_pos s hs0 _ _))
    exact Finset.single_le_sum (fun b _ => mul_nonneg (hq b) (coordinateVarianceGaussianDensity_pos s hs0 _ _).le)
      (Finset.mem_univ a)
  have hhi : Real.log (gaussianVarianceMixtureDensity s q v x) ≤ Real.log C :=
    Real.log_le_log (gaussianVarianceMixtureDensity_pos s hs0 q v hq ht x) (gaussianVarianceMixtureDensity_le_ceiling s hs0 q v hq ht x)
  change |Real.log (gaussianVarianceMixtureDensity s q v x)| ≤
    |Real.log (q a) + Real.log (coordinateVarianceGaussianDensity s (v a) x)| + |Real.log C|
  apply abs_le.mpr
  constructor
  · have h := neg_abs_le (Real.log (q a) + Real.log (coordinateVarianceGaussianDensity s (v a) x))
    linarith [abs_nonneg (Real.log C)]
  · have h := le_abs_self (Real.log C)
    linarith [abs_nonneg (Real.log (q a) + Real.log (coordinateVarianceGaussianDensity s (v a) x))]


theorem integrable_gaussianMixtureDensity_mul_log_varianceMixture (s : NNReal) (hs0 : s ≠ 0) (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    Integrable (fun x => gaussianMixtureDensity w u x * Real.log (gaussianVarianceMixtureDensity s q v x)) := by
  have h := integrable_log_gaussianVarianceMixtureDensity_cross s hs0 w u hw hs q v hq ht
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  simpa only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul] using h

/-- Gibbs comparison with another finite Gaussian mixture. -/
theorem gaussianMixtureEntropy_le_varianceMixture_crossEntropy (s : NNReal) (hs0 : s ≠ 0) (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    gaussianMixtureEntropy w u ≤
      -(∫ x, gaussianMixtureDensity w u x * Real.log (gaussianVarianceMixtureDensity s q v x)) := by
  have hp (x : ι → ℝ) :
      gaussianMixtureDensity w u x * Real.log (gaussianVarianceMixtureDensity s q v x) -
        gaussianMixtureDensity w u x * Real.log (gaussianMixtureDensity w u x) ≤
      gaussianVarianceMixtureDensity s q v x - gaussianMixtureDensity w u x := by
    have hf := gaussianMixtureDensity_pos w u hw hs x
    have hg := gaussianVarianceMixtureDensity_pos s hs0 q v hq ht x
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hg hf)) hf.le
    rw [Real.log_div hg.ne' hf.ne'] at h
    have heq : gaussianMixtureDensity w u x *
        (gaussianVarianceMixtureDensity s q v x / gaussianMixtureDensity w u x - 1) =
        gaussianVarianceMixtureDensity s q v x - gaussianMixtureDensity w u x := by field_simp
    rw [heq] at h
    nlinarith
  have h := integral_mono
    ((integrable_gaussianMixtureDensity_mul_log_varianceMixture s hs0 w u hw hs q v hq ht).sub
      (integrable_gaussianMixtureDensity_mul_log w u hw hs))
    ((integrable_gaussianVarianceMixtureDensity s q v).sub (integrable_gaussianMixtureDensity w u)) hp
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_gaussianMixtureDensity_mul_log_varianceMixture s hs0 w u hw hs q v hq ht)
      (integrable_gaussianMixtureDensity_mul_log w u hw hs),
    integral_sub (integrable_gaussianVarianceMixtureDensity s q v) (integrable_gaussianMixtureDensity w u),
    integral_gaussianVarianceMixtureDensity s hs0, integral_gaussianMixtureDensity, hs, ht] at h
  unfold gaussianMixtureEntropy
  linarith

theorem integrable_coordinateGaussianDensity_mul_log_varianceMixture (s : NNReal) (hs0 : s ≠ 0) (z : ι → ℝ)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    Integrable (fun x => coordinateGaussianDensity z x * Real.log (gaussianVarianceMixtureDensity s q v x)) := by
  simpa [gaussianMixtureDensity] using integrable_gaussianMixtureDensity_mul_log_varianceMixture s hs0
    (fun _ : Unit => (1 : ℝ)) (fun _ => z) (by simp) (by simp) q v hq ht

theorem integral_coordinateGaussianDensity_mul_log_variance (s : NNReal) (hs0 : s ≠ 0)
    (z y : ι → ℝ) :
    ∫ x, coordinateGaussianDensity z x * Real.log (coordinateVarianceGaussianDensity s y x) =
      (Fintype.card ι : ℝ) * Real.log (Real.sqrt (2 * Real.pi * s))⁻¹ -
        ((Fintype.card ι : ℝ) + ∑ j, (z j - y j) ^ 2) / (2 * s) := by
  simpa [gaussianMixtureDensity] using integral_gaussianMixtureDensity_mul_log_variance s hs0
    (fun _ : Unit => (1 : ℝ)) (fun _ => z) (by simp) y

/-- One positive reference component supplies a cross-entropy lower bound. -/
theorem integral_coordinateGaussianDensity_log_varianceMixture_ge (s : NNReal) (hs0 : s ≠ 0) (z : ι → ℝ)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1)
    (b : Κ) (hb : 0 < q b) :
    Real.log (q b) + (Fintype.card ι : ℝ) * Real.log (Real.sqrt (2 * Real.pi * s))⁻¹ -
      ((Fintype.card ι : ℝ) + ∑ j, (z j - v b j) ^ 2) / (2 * s) ≤
      ∫ x, coordinateGaussianDensity z x * Real.log (gaussianVarianceMixtureDensity s q v x) := by
  have hc : Integrable (fun x => coordinateGaussianDensity z x * Real.log (coordinateVarianceGaussianDensity s (v b) x)) := by
    simpa [gaussianMixtureDensity] using integrable_gaussianMixtureDensity_mul_log_variance s hs0
      (fun _ : Unit => (1 : ℝ)) (fun _ => z) (by simp) (by simp) (v b)
  have hp (x : ι → ℝ) : coordinateGaussianDensity z x * Real.log (q b) +
      coordinateGaussianDensity z x * Real.log (coordinateVarianceGaussianDensity s (v b) x) ≤
      coordinateGaussianDensity z x * Real.log (gaussianVarianceMixtureDensity s q v x) := by
    have h : Real.log (q b) + Real.log (coordinateVarianceGaussianDensity s (v b) x) ≤
        Real.log (gaussianVarianceMixtureDensity s q v x) := by
      rw [← Real.log_mul hb.ne' (coordinateVarianceGaussianDensity_pos s hs0 _ _).ne']
      apply Real.log_le_log (mul_pos hb (coordinateVarianceGaussianDensity_pos s hs0 _ _))
      exact Finset.single_le_sum (fun a _ => mul_nonneg (hq a) (coordinateVarianceGaussianDensity_pos s hs0 _ _).le)
        (Finset.mem_univ b)
    simpa only [mul_add] using mul_le_mul_of_nonneg_left h (coordinateGaussianDensity_pos z x).le
  have h := integral_mono (((integrable_coordinateGaussianDensity z).mul_const _).add hc)
    (integrable_coordinateGaussianDensity_mul_log_varianceMixture s hs0 z q v hq ht) hp
  simp only [Pi.add_apply] at h
  rw [integral_add ((integrable_coordinateGaussianDensity z).mul_const _) hc,
    integral_mul_const, integral_coordinateGaussianDensity,
    integral_coordinateGaussianDensity_mul_log_variance s hs0, one_mul] at h
  linarith

/-- A choice of positive reference component for each centre gives a coding
cost plus a squared-distance entropy bound. -/
theorem gaussianMixtureEntropy_le_variance_assignment (s : NNReal) (hs0 : s ≠ 0) (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1)
    (label : Ω → Κ) (hl : ∀ a, 0 < q (label a)) :
    gaussianMixtureEntropy w u ≤ (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * s) +
      ∑ a, w a * (-Real.log (q (label a)) + ((Fintype.card ι : ℝ) + ∑ j, (u a j - v (label a) j) ^ 2) / (2 * s)) := by
  have h := gaussianMixtureEntropy_le_varianceMixture_crossEntropy s hs0 w u hw hs q v hq ht
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    mul_le_mul_of_nonneg_left (integral_coordinateGaussianDensity_log_varianceMixture_ge s hs0 (u a) q v hq ht
      (label a) (hl a)) (hw a))
  have heq : (∫ x, gaussianMixtureDensity w u x * Real.log (gaussianVarianceMixtureDensity s q v x)) =
      ∑ a, w a * ∫ x, coordinateGaussianDensity (u a) x * Real.log (gaussianVarianceMixtureDensity s q v x) := by
    change (∫ x, (∑ a, w a * coordinateGaussianDensity (u a) x) *
      Real.log (gaussianVarianceMixtureDensity s q v x)) = _
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ (fun a _ =>
      (integrable_coordinateGaussianDensity_mul_log_varianceMixture s hs0 (u a) q v hq ht).const_mul (w a))]
    simp only [integral_const_mul]
  rw [heq] at h
  have halg : (∑ a, w a * (Real.log (q (label a)) +
      (Fintype.card ι : ℝ) * Real.log (Real.sqrt (2 * Real.pi * s))⁻¹ -
        ((Fintype.card ι : ℝ) + ∑ j, (u a j - v (label a) j) ^ 2) / (2 * s))) =
      (Fintype.card ι : ℝ) * Real.log (Real.sqrt (2 * Real.pi * s))⁻¹ -
        ∑ a, w a * (-Real.log (q (label a)) + ((Fintype.card ι : ℝ) + ∑ j, (u a j - v (label a) j) ^ 2) / (2 * s)) := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_neg,
      Finset.sum_neg_distrib]
    rw [← Finset.sum_mul, hs, one_mul]
    ring
  have hs' : (0 : ℝ) < s := by exact_mod_cast (pos_iff_ne_zero.mpr hs0)
  rw [halg, Real.log_inv, Real.log_sqrt (by positivity)] at hb
  linarith

/-- Entropy from a finite cover: no conditional entropy or maximum-entropy input. -/
theorem gaussianMixtureEntropy_variance_finite_cover [Nonempty Κ] (s : NNReal) (hs0 : s ≠ 0) (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (v : Κ → ι → ℝ)
    (label : Ω → Κ) (r : ℝ) (hr : ∀ a, ∑ j, (u a j - v (label a) j) ^ 2 ≤ r ^ 2) :
    gaussianMixtureEntropy w u ≤ (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * s) +
      Real.log (Fintype.card Κ) + ((Fintype.card ι : ℝ) + r ^ 2) / (2 * s) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast (pos_iff_ne_zero.mpr hs0)
  have hn : (0 : ℝ) < Fintype.card Κ := by exact_mod_cast Fintype.card_pos
  have hq : ∑ _b : Κ, (Fintype.card Κ : ℝ)⁻¹ = 1 := by
    simp [hn.ne']
  have h := gaussianMixtureEntropy_le_variance_assignment s hs0 w u hw hs (fun _ => (Fintype.card Κ : ℝ)⁻¹) v
    (fun _ => (inv_pos.mpr hn).le) hq label (fun _ => inv_pos.mpr hn)
  simp only [Real.log_inv, neg_neg] at h
  have hb : (∑ a, w a * (Real.log (Fintype.card Κ) +
      ((Fintype.card ι : ℝ) + ∑ j, (u a j - v (label a) j) ^ 2) / (2 * s))) ≤ Real.log (Fintype.card Κ) + ((Fintype.card ι : ℝ) + r ^ 2) / (2 * s) := by
    calc
      _ ≤ ∑ a, w a * (Real.log (Fintype.card Κ) + ((Fintype.card ι : ℝ) + r ^ 2) / (2 * s)) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (div_le_div_of_nonneg_right (add_le_add (le_refl _) (hr a))
          (show (0 : ℝ) ≤ 2 * s by positivity))) (hw a))
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  linarith

end Vtlean.Finitary
