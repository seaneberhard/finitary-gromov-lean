import Vtlean.Finitary.SharpKL
import Vtlean.Finitary.GaussianPairing

/-! # Relative-entropy Cauchy--Schwarz for positive probability densities

The pointwise sharp logarithm inequality is unchanged. Its integral version
uses genuinely integrable triangular discrimination and weighted second moments.
-/

namespace Vtlean.Finitary

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The manuscript's coefficients `2/3` and `4/3` also hold for positive
normalized densities, with explicit analytic hypotheses. -/
theorem sharpKL_density_cauchySchwarz (p q f : X → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hpm : Measurable p) (hqm : Measurable q) (hfm : Measurable f)
    (hpi : Integrable p μ) (hqi : Integrable q μ)
    (hpn : ∫ x, p x ∂μ = 1) (hqn : ∫ x, q x ∂μ = 1)
    (hkl : Integrable (fun x => p x * Real.log (p x / q x)) μ)
    (hpf : Integrable (fun x => p x * f x) μ)
    (hqf : Integrable (fun x => q x * f x) μ)
    (hpf2 : Integrable (fun x => p x * f x ^ 2) μ)
    (hqf2 : Integrable (fun x => q x * f x ^ 2) μ) :
    ((∫ x, p x * f x ∂μ) - ∫ x, q x * f x ∂μ) ^ 2 ≤
      (2 / 3 : ℝ) * (∫ x, p x * Real.log (p x / q x) ∂μ) * (∫ x, p x * f x ^ 2 ∂μ) +
      (4 / 3 : ℝ) * (∫ x, p x * Real.log (p x / q x) ∂μ) * (∫ x, q x * f x ^ 2 ∂μ) := by
  let A : X → ℝ := fun x => (p x - q x) ^ 2 / (p x + 2 * q x)
  let B : X → ℝ := fun x => (p x + 2 * q x) * f x ^ 2
  have hden (x) : 0 < p x + 2 * q x := add_pos (hp x) (mul_pos (by norm_num) (hq x))
  have hA0 (x) : 0 ≤ A x := div_nonneg (sq_nonneg _) (hden x).le
  have hB0 (x) : 0 ≤ B x := mul_nonneg (hden x).le (sq_nonneg _)
  have hAB (x) : A x * B x = ((p x - q x) * f x) ^ 2 := by
    dsimp [A, B]
    rw [← mul_assoc, div_mul_cancel₀ _ (hden x).ne', mul_pow]
  have hpt (x) : A x ≤ (2 / 3 : ℝ) * (p x * Real.log (p x / q x) - p x + q x) :=
    sharpKL_mass_bound (hp x).le (hq x).le (fun h => False.elim ((hq x).ne' h))
  have hAm : Measurable A := ((hpm.sub hqm).pow_const 2).div (hpm.add (hqm.const_mul 2))
  have hBm : Measurable B := (hpm.add (hqm.const_mul 2)).mul (hfm.pow_const 2)
  have hAi : Integrable A μ := by
    apply (((hkl.sub hpi).add hqi).const_mul (2 / 3 : ℝ)).mono' hAm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hA0 x), Pi.sub_apply, Pi.add_apply] using hpt x
  have hBi : Integrable B μ := by
    have h := hpf2.add (hqf2.const_mul 2)
    apply h.congr
    exact Filter.Eventually.of_forall (fun x => by dsimp [B]; ring)
  have hLi : Integrable (fun x => p x * Real.log (p x / q x) - p x) μ := hkl.sub hpi
  have hAint : (∫ x, A x ∂μ) ≤
      (2 / 3 : ℝ) * ∫ x, p x * Real.log (p x / q x) ∂μ := by
    have h := integral_mono hAi (((hkl.sub hpi).add hqi).const_mul (2 / 3 : ℝ)) hpt
    simp only [Pi.sub_apply, Pi.add_apply] at h
    rw [integral_const_mul, integral_add hLi hqi,
      integral_sub hkl hpi, hpn, hqn] at h
    simpa using h
  have hBint : (∫ x, B x ∂μ) =
      (∫ x, p x * f x ^ 2 ∂μ) + 2 * ∫ x, q x * f x ^ 2 ∂μ := by
    have he : B = fun x => p x * f x ^ 2 + 2 * (q x * f x ^ 2) := by
      funext x
      dsimp [B]
      ring
    rw [he, integral_add hpf2 (hqf2.const_mul 2), integral_const_mul]
  have hAsq (x) : Real.sqrt (A x) ^ 2 = A x := Real.sq_sqrt (hA0 x)
  have hBsq (x) : Real.sqrt (B x) ^ 2 = B x := Real.sq_sqrt (hB0 x)
  have hAl2 : MemLp (fun x => Real.sqrt (A x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq hAm.sqrt.aestronglyMeasurable).mpr
    simpa only [hAsq] using hAi
  have hBl2 : MemLp (fun x => Real.sqrt (B x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq hBm.sqrt.aestronglyMeasurable).mpr
    simpa only [hBsq] using hBi
  have hfactor (x) : |(p x - q x) * f x| = Real.sqrt (A x) * Real.sqrt (B x) := by
    rw [← Real.sqrt_mul (hA0 x), hAB, Real.sqrt_sq_eq_abs]
  have hd : (∫ x, p x * f x ∂μ) - ∫ x, q x * f x ∂μ =
      ∫ x, (p x - q x) * f x ∂μ := by
    rw [← integral_sub hpf hqf]
    congr 1
    funext x
    ring
  have hn := norm_integral_le_integral_norm (f := fun x => (p x - q x) * f x) (μ := μ)
  simp only [Real.norm_eq_abs, hfactor] at hn
  have hcs := integral_mul_le_sqrt_sq_mul_sqrt_sq hAl2 hBl2
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
  simp_rw [hAsq, hBsq] at hcs
  have hfin : |(∫ x, p x * f x ∂μ) - ∫ x, q x * f x ∂μ| ≤
      Real.sqrt (∫ x, A x ∂μ) * Real.sqrt (∫ x, B x ∂μ) := by
    rw [hd]
    exact hn.trans hcs
  have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hfin
  have hAint0 : 0 ≤ ∫ x, A x ∂μ := integral_nonneg (fun x => hA0 x)
  have hBint0 : 0 ≤ ∫ x, B x ∂μ := integral_nonneg (fun x => hB0 x)
  rw [sq_abs, mul_pow, Real.sq_sqrt hAint0, Real.sq_sqrt hBint0] at hsq
  calc
    _ ≤ (∫ x, A x ∂μ) * ∫ x, B x ∂μ := hsq
    _ ≤ ((2 / 3 : ℝ) * ∫ x, p x * Real.log (p x / q x) ∂μ) * ∫ x, B x ∂μ :=
      mul_le_mul_of_nonneg_right hAint hBint0
    _ = _ := by rw [hBint]; ring

end Vtlean.Finitary
