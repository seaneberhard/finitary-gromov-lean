import Vtlean.Finitary.GaussianEntropyBound

/-! # Gaussian entropy from a finite cover

Compare with a mixture of Gaussians at the covering centres. This avoids
conditional entropy and the Gaussian maximum-entropy theorem.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω Κ : Type*} [Fintype ι] [Fintype Ω] [Fintype Κ]

/-- Log densities of any finite Gaussian mixture are integrable under any other. -/
theorem integrable_log_gaussianMixtureDensity_cross (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    Integrable (fun x => Real.log (gaussianMixtureDensity q v x)) (gaussianMixtureMeasure w u) := by
  have := isProbabilityMeasure_gaussianMixtureMeasure w u hw hs
  have hex : ∃ a, 0 < q a := by
    by_contra! h
    have hz : ∑ a, q a = 0 := Finset.sum_eq_zero (fun a _ => le_antisymm (h a) (hq a))
    linarith
  obtain ⟨a, ha⟩ := hex
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι
  have hl : Integrable (fun x => Real.log (q a) + Real.log (coordinateGaussianDensity (v a) x))
      (gaussianMixtureMeasure w u) :=
    (integrable_const _).add (integrable_log_coordinateGaussianDensity w u hw hs (v a))
  apply (hl.abs.add (integrable_const |Real.log C|)).mono'
    (((continuous_gaussianMixtureDensity q v).log
      (fun x => (gaussianMixtureDensity_pos q v hq ht x).ne')).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  have hlo : Real.log (q a) + Real.log (coordinateGaussianDensity (v a) x) ≤
      Real.log (gaussianMixtureDensity q v x) := by
    rw [← Real.log_mul ha.ne' (coordinateGaussianDensity_pos _ _).ne']
    apply Real.log_le_log (mul_pos ha (coordinateGaussianDensity_pos _ _))
    exact Finset.single_le_sum (fun b _ => mul_nonneg (hq b) (coordinateGaussianDensity_pos _ _).le)
      (Finset.mem_univ a)
  have hhi : Real.log (gaussianMixtureDensity q v x) ≤ Real.log C :=
    Real.log_le_log (gaussianMixtureDensity_pos q v hq ht x) (gaussianMixtureDensity_le_ceiling q v hq ht x)
  change |Real.log (gaussianMixtureDensity q v x)| ≤
    |Real.log (q a) + Real.log (coordinateGaussianDensity (v a) x)| + |Real.log C|
  apply abs_le.mpr
  constructor
  · have h := neg_abs_le (Real.log (q a) + Real.log (coordinateGaussianDensity (v a) x))
    linarith [abs_nonneg (Real.log C)]
  · have h := le_abs_self (Real.log C)
    linarith [abs_nonneg (Real.log (q a) + Real.log (coordinateGaussianDensity (v a) x))]


theorem integrable_gaussianMixtureDensity_mul_log_mixture (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    Integrable (fun x => gaussianMixtureDensity w u x * Real.log (gaussianMixtureDensity q v x)) := by
  have h := integrable_log_gaussianMixtureDensity_cross w u hw hs q v hq ht
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  simpa only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul] using h

/-- Gibbs comparison with another finite Gaussian mixture. -/
theorem gaussianMixtureEntropy_le_mixture_crossEntropy (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    gaussianMixtureEntropy w u ≤
      -(∫ x, gaussianMixtureDensity w u x * Real.log (gaussianMixtureDensity q v x)) := by
  have hp (x : ι → ℝ) :
      gaussianMixtureDensity w u x * Real.log (gaussianMixtureDensity q v x) -
        gaussianMixtureDensity w u x * Real.log (gaussianMixtureDensity w u x) ≤
      gaussianMixtureDensity q v x - gaussianMixtureDensity w u x := by
    have hf := gaussianMixtureDensity_pos w u hw hs x
    have hg := gaussianMixtureDensity_pos q v hq ht x
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hg hf)) hf.le
    rw [Real.log_div hg.ne' hf.ne'] at h
    have heq : gaussianMixtureDensity w u x *
        (gaussianMixtureDensity q v x / gaussianMixtureDensity w u x - 1) =
        gaussianMixtureDensity q v x - gaussianMixtureDensity w u x := by field_simp
    rw [heq] at h
    nlinarith
  have h := integral_mono
    ((integrable_gaussianMixtureDensity_mul_log_mixture w u hw hs q v hq ht).sub
      (integrable_gaussianMixtureDensity_mul_log w u hw hs))
    ((integrable_gaussianMixtureDensity q v).sub (integrable_gaussianMixtureDensity w u)) hp
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_gaussianMixtureDensity_mul_log_mixture w u hw hs q v hq ht)
      (integrable_gaussianMixtureDensity_mul_log w u hw hs),
    integral_sub (integrable_gaussianMixtureDensity q v) (integrable_gaussianMixtureDensity w u),
    integral_gaussianMixtureDensity, integral_gaussianMixtureDensity, hs, ht] at h
  unfold gaussianMixtureEntropy
  linarith

theorem integrable_coordinateGaussianDensity_mul_log_mixture (z : ι → ℝ)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) :
    Integrable (fun x => coordinateGaussianDensity z x * Real.log (gaussianMixtureDensity q v x)) := by
  simpa [gaussianMixtureDensity] using integrable_gaussianMixtureDensity_mul_log_mixture
    (fun _ : Unit => (1 : ℝ)) (fun _ => z) (by simp) (by simp) q v hq ht

theorem integral_coordinateGaussianDensity_mul_log_coordinate (z y : ι → ℝ) :
    ∫ x, coordinateGaussianDensity z x * Real.log (coordinateGaussianDensity y x) =
      (Fintype.card ι : ℝ) * (Real.log (Real.sqrt (2 * Real.pi))⁻¹ - 1 / 2) -
        (1 / 2 : ℝ) * ∑ j, (z j - y j) ^ 2 := by
  simpa [gaussianMixtureDensity] using integral_gaussianMixtureDensity_mul_log_coordinate
    (fun _ : Unit => (1 : ℝ)) (fun _ => z) (by simp) y

/-- One positive reference component supplies a cross-entropy lower bound. -/
theorem integral_coordinateGaussianDensity_log_mixture_ge (z : ι → ℝ)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1)
    (b : Κ) (hb : 0 < q b) :
    Real.log (q b) + (Fintype.card ι : ℝ) * (Real.log (Real.sqrt (2 * Real.pi))⁻¹ - 1 / 2) -
      (1 / 2 : ℝ) * ∑ j, (z j - v b j) ^ 2 ≤
      ∫ x, coordinateGaussianDensity z x * Real.log (gaussianMixtureDensity q v x) := by
  have hc : Integrable (fun x => coordinateGaussianDensity z x * Real.log (coordinateGaussianDensity (v b) x)) := by
    simpa [gaussianMixtureDensity] using integrable_gaussianMixtureDensity_mul_log_coordinate
      (fun _ : Unit => (1 : ℝ)) (fun _ => z) (by simp) (by simp) (v b)
  have hp (x : ι → ℝ) : coordinateGaussianDensity z x * Real.log (q b) +
      coordinateGaussianDensity z x * Real.log (coordinateGaussianDensity (v b) x) ≤
      coordinateGaussianDensity z x * Real.log (gaussianMixtureDensity q v x) := by
    have h : Real.log (q b) + Real.log (coordinateGaussianDensity (v b) x) ≤
        Real.log (gaussianMixtureDensity q v x) := by
      rw [← Real.log_mul hb.ne' (coordinateGaussianDensity_pos _ _).ne']
      apply Real.log_le_log (mul_pos hb (coordinateGaussianDensity_pos _ _))
      exact Finset.single_le_sum (fun a _ => mul_nonneg (hq a) (coordinateGaussianDensity_pos _ _).le)
        (Finset.mem_univ b)
    simpa only [mul_add] using mul_le_mul_of_nonneg_left h (coordinateGaussianDensity_pos z x).le
  have h := integral_mono (((integrable_coordinateGaussianDensity z).mul_const _).add hc)
    (integrable_coordinateGaussianDensity_mul_log_mixture z q v hq ht) hp
  simp only [Pi.add_apply] at h
  rw [integral_add ((integrable_coordinateGaussianDensity z).mul_const _) hc,
    integral_mul_const, integral_coordinateGaussianDensity,
    integral_coordinateGaussianDensity_mul_log_coordinate, one_mul] at h
  linarith

/-- A choice of positive reference component for each centre gives a coding
cost plus a squared-distance entropy bound. -/
theorem gaussianMixtureEntropy_le_assignment (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (q : Κ → ℝ) (v : Κ → ι → ℝ) (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1)
    (label : Ω → Κ) (hl : ∀ a, 0 < q (label a)) :
    gaussianMixtureEntropy w u ≤ (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) +
      ∑ a, w a * (-Real.log (q (label a)) + (1 / 2 : ℝ) * ∑ j, (u a j - v (label a) j) ^ 2) := by
  have h := gaussianMixtureEntropy_le_mixture_crossEntropy w u hw hs q v hq ht
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    mul_le_mul_of_nonneg_left (integral_coordinateGaussianDensity_log_mixture_ge (u a) q v hq ht
      (label a) (hl a)) (hw a))
  have heq : (∫ x, gaussianMixtureDensity w u x * Real.log (gaussianMixtureDensity q v x)) =
      ∑ a, w a * ∫ x, coordinateGaussianDensity (u a) x * Real.log (gaussianMixtureDensity q v x) := by
    change (∫ x, (∑ a, w a * coordinateGaussianDensity (u a) x) *
      Real.log (gaussianMixtureDensity q v x)) = _
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ (fun a _ =>
      (integrable_coordinateGaussianDensity_mul_log_mixture (u a) q v hq ht).const_mul (w a))]
    simp only [integral_const_mul]
  rw [heq] at h
  have halg : (∑ a, w a * (Real.log (q (label a)) +
      (Fintype.card ι : ℝ) * (Real.log (Real.sqrt (2 * Real.pi))⁻¹ - 1 / 2) -
        (1 / 2 : ℝ) * ∑ j, (u a j - v (label a) j) ^ 2)) =
      (Fintype.card ι : ℝ) * (Real.log (Real.sqrt (2 * Real.pi))⁻¹ - 1 / 2) -
        ∑ a, w a * (-Real.log (q (label a)) + (1 / 2 : ℝ) * ∑ j, (u a j - v (label a) j) ^ 2) := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_neg,
      Finset.sum_neg_distrib]
    rw [← Finset.sum_mul, hs, one_mul]
    ring
  rw [halg, Real.log_inv, Real.log_sqrt (by positivity)] at hb
  linarith

/-- Entropy from a finite cover: no conditional entropy or maximum-entropy input. -/
theorem gaussianMixtureEntropy_finite_cover [Nonempty Κ] (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (v : Κ → ι → ℝ)
    (label : Ω → Κ) (r : ℝ) (hr : ∀ a, ∑ j, (u a j - v (label a) j) ^ 2 ≤ r ^ 2) :
    gaussianMixtureEntropy w u ≤ (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) +
      Real.log (Fintype.card Κ) + r ^ 2 / 2 := by
  have hn : (0 : ℝ) < Fintype.card Κ := by exact_mod_cast Fintype.card_pos
  have hq : ∑ _b : Κ, (Fintype.card Κ : ℝ)⁻¹ = 1 := by
    simp [hn.ne']
  have h := gaussianMixtureEntropy_le_assignment w u hw hs (fun _ => (Fintype.card Κ : ℝ)⁻¹) v
    (fun _ => (inv_pos.mpr hn).le) hq label (fun _ => inv_pos.mpr hn)
  simp only [Real.log_inv, neg_neg] at h
  have hb : (∑ a, w a * (Real.log (Fintype.card Κ) +
      (1 / 2 : ℝ) * ∑ j, (u a j - v (label a) j) ^ 2)) ≤ Real.log (Fintype.card Κ) + r ^ 2 / 2 := by
    calc
      _ ≤ ∑ a, w a * (Real.log (Fintype.card Κ) + r ^ 2 / 2) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (by linarith [hr a]) (hw a))
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  linarith

/-- A covering hypothesis supplies the assignment, so no labels are required as input. -/
theorem gaussianMixtureEntropy_of_cover [Nonempty Κ] (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (v : Κ → ι → ℝ) (r : ℝ)
    (hcover : ∀ a, ∃ b, ∑ j, (u a j - v b j) ^ 2 ≤ r ^ 2) :
    0 ≤ gaussianMixtureEntropy w u - (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ∧
    gaussianMixtureEntropy w u - (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ≤
      Real.log (Fintype.card Κ) + r ^ 2 / 2 := by
  classical
  choose label hl using hcover
  have hlo := gaussianMixtureEntropy_ge_gaussian_explicit w u hw hs
  have hhi := gaussianMixtureEntropy_finite_cover w u hw hs v label r hl
  constructor <;> linarith

end Vtlean.Finitary
