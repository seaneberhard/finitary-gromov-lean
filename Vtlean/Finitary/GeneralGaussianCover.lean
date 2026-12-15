import Vtlean.Finitary.GeneralGaussianComparison
import Vtlean.Finitary.GeneralGaussianEntropyLower
import Vtlean.Finitary.GaussianLogCover

/-! # Sharp Gaussian entropy covering bounds for general probability laws -/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω Κ : Type*} [Fintype ι] [MeasurableSpace Ω] [Fintype Κ]

/-- Every positive normalized finite Gaussian reference has a quadratic log bound. -/
theorem exists_gaussianVarianceMixture_log_radius_bound
    (s : NNReal) (hs0 : s ≠ 0) (q : Κ → ℝ) (v : Κ → ι → ℝ)
    (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b = 1) (b : Κ) (hb : 0 < q b) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x, |Real.log (gaussianVarianceMixtureDensity s q v x)| ≤
      H * (1 + ∑ j, x j ^ 2) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast (pos_iff_ne_zero.mpr hs0)
  let A := |Real.log (q b)| + (Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi * s))⁻¹| +
    (∑ j, (v b j) ^ 2) / s + |Real.log ((Real.sqrt (2 * Real.pi * s))⁻¹ ^ Fintype.card ι)|
  let B : ℝ := (s : ℝ)⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨A + B, add_nonneg hA hB, fun x => ?_⟩
  have hlo : Real.log (q b) + Real.log (coordinateVarianceGaussianDensity s (v b) x) ≤
      Real.log (gaussianVarianceMixtureDensity s q v x) := by
    rw [← Real.log_mul hb.ne' (coordinateVarianceGaussianDensity_pos s hs0 _ _).ne']
    exact Real.log_le_log (mul_pos hb (coordinateVarianceGaussianDensity_pos s hs0 _ _))
      (Finset.single_le_sum (fun a _ => mul_nonneg (hq a) (coordinateVarianceGaussianDensity_pos s hs0 _ _).le)
        (Finset.mem_univ b))
  have hker : -((Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi * s))⁻¹| +
      (∑ j, (x j ^ 2 + (v b j) ^ 2)) / s) ≤ Real.log (coordinateVarianceGaussianDensity s (v b) x) := by
    rw [log_coordinateVarianceGaussianDensity s hs0]
    have hj (j : ι) :
        -|Real.log (Real.sqrt (2 * Real.pi * s))⁻¹| - (x j ^ 2 + (v b j) ^ 2) / s ≤
          Real.log (Real.sqrt (2 * Real.pi * s))⁻¹ - (x j - v b j) ^ 2 / (2 * s) := by
      have hsq : (x j - v b j) ^ 2 ≤ 2 * (x j ^ 2 + (v b j) ^ 2) := by
        nlinarith [sq_nonneg (x j + v b j)]
      have hr : (x j - v b j) ^ 2 / (2 * s) ≤ (x j ^ 2 + (v b j) ^ 2) / s := by
        calc
          _ ≤ (2 * (x j ^ 2 + (v b j) ^ 2)) / (2 * s) :=
            div_le_div_of_nonneg_right hsq (by positivity)
          _ = _ := by field_simp
      linarith [neg_abs_le (Real.log (Real.sqrt (2 * Real.pi * s))⁻¹)]
    have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
    simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, neg_mul, neg_sub,
      neg_add, sub_eq_add_neg] using hh
  have hhi := Real.log_le_log (gaussianVarianceMixtureDensity_pos s hs0 q v hq ht x)
    (gaussianVarianceMixtureDensity_le_ceiling s hs0 q v hq ht x)
  have hab : |Real.log (gaussianVarianceMixtureDensity s q v x)| ≤ A + B * ∑ j, x j ^ 2 := by
    rw [Finset.sum_add_distrib, add_div] at hker
    dsimp [A, B]
    rw [mul_comm ((s : ℝ)⁻¹), ← div_eq_mul_inv]
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (Real.log (q b)),
        abs_nonneg (Real.log ((Real.sqrt (2 * Real.pi * s))⁻¹ ^ Fintype.card ι))]
    · have hc : 0 ≤ (Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi * s))⁻¹| +
          (∑ j, (v b j) ^ 2) / s + (∑ j, x j ^ 2) / s := by positivity
      linarith [le_abs_self (Real.log ((Real.sqrt (2 * Real.pi * s))⁻¹ ^ Fintype.card ι)),
        abs_nonneg (Real.log (q b))]
  have hr : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact hab.trans (by nlinarith [mul_nonneg hA hr])

/-- A finite almost-everywhere cover bounds entropy using any positive reference variance. -/
theorem generalGaussianEntropy_variance_cover [Nonempty Κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M)
    (s : NNReal) (hs0 : s ≠ 0) (v : Κ → ι → ℝ) (r : ℝ)
    (hcover : ∀ᵐ a ∂μ, ∃ b, ∑ j, (u a j - v b j) ^ 2 ≤ r ^ 2) :
    generalGaussianEntropy μ u ≤ (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * s) +
      Real.log (Fintype.card Κ) + ((Fintype.card ι : ℝ) + r ^ 2) / (2 * s) := by
  classical
  have hs : (0 : ℝ) < s := by exact_mod_cast (pos_iff_ne_zero.mpr hs0)
  have hn : (0 : ℝ) < Fintype.card Κ := by exact_mod_cast Fintype.card_pos
  let q : Κ → ℝ := fun _ => (Fintype.card Κ : ℝ)⁻¹
  have hq : ∀ b, 0 ≤ q b := fun _ => (inv_pos.mpr hn).le
  have ht : ∑ b, q b = 1 := by simp [q, hn.ne']
  let g := gaussianVarianceMixtureDensity s q v
  have hg := continuous_gaussianVarianceMixtureDensity s q v
  have hgp := gaussianVarianceMixtureDensity_pos s hs0 q v hq ht
  obtain ⟨H, hH, hlog⟩ := exists_gaussianVarianceMixture_log_radius_bound s hs0 q v hq ht
    (Classical.arbitrary Κ) (inv_pos.mpr hn)
  have h := generalGaussianEntropy_le_reference_crossEntropy μ u hu M hM0 hM g hg hgp
    (integrable_gaussianVarianceMixtureDensity s q v)
    (by rw [integral_gaussianVarianceMixtureDensity s hs0, ht]) H hH hlog
  have hk := integrable_coordinateGaussianKernel_mul_log_reference μ u hu M hM g hg hgp H hH hlog
  have hb : ∀ᵐ a ∂μ,
      Real.log ((Fintype.card Κ : ℝ)⁻¹) +
        (Fintype.card ι : ℝ) * Real.log (Real.sqrt (2 * Real.pi * s))⁻¹ -
        ((Fintype.card ι : ℝ) + r ^ 2) / (2 * s) ≤
      ∫ x, coordinateGaussianDensity (u a) x * Real.log (g x) := by
    filter_upwards [hcover] with a ha
    obtain ⟨b, hb⟩ := ha
    have hh := integral_coordinateGaussianDensity_log_varianceMixture_ge s hs0 (u a) q v hq ht b
      (inv_pos.mpr hn)
    have hd := div_le_div_of_nonneg_right (add_le_add (le_refl (Fintype.card ι : ℝ)) hb)
      (show (0 : ℝ) ≤ 2 * s by positivity)
    exact (by dsimp [q, g] at *; linarith)
  have hb' := integral_mono_ae (integrable_const _) hk.integral_prod_left hb
  rw [← integral_generalGaussianDensity_mul_log_reference μ u hu M hM g hg hgp H hH hlog] at hb'
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Real.log_inv] at hb'
  rw [Real.log_sqrt (by positivity)] at hb'
  linarith

/-- Optimizing the reference variance gives the dimension-sensitive logarithmic bound. -/
theorem generalGaussianEntropy_log_cover_of_budget [Nonempty Κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M)
    (v : Κ → ι → ℝ) (r : ℝ)
    (hcover : ∀ᵐ a ∂μ, ∃ b, ∑ j, (u a j - v b j) ^ 2 ≤ r ^ 2) :
    generalGaussianEntropy μ u ≤ (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) +
      Real.log (Fintype.card Κ) +
      (Fintype.card ι : ℝ) / 2 * Real.log (1 + r ^ 2 / Fintype.card ι) := by
  classical
  by_cases hD : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hD
    have hf (x : ι → ℝ) : generalGaussianDensity μ u x = 1 := by
      simp [generalGaussianDensity, coordinateGaussianDensity]
    have he : generalGaussianEntropy μ u = 0 := by simp [generalGaussianEntropy, hf]
    rw [he]
    simpa [hD] using Real.log_nonneg (show (1 : ℝ) ≤ Fintype.card Κ by
      exact_mod_cast Fintype.card_pos)
  · have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Nat.pos_of_ne_zero hD
    let s : NNReal := ⟨1 + r ^ 2 / Fintype.card ι, by positivity⟩
    have hsval : (s : ℝ) = 1 + r ^ 2 / Fintype.card ι := rfl
    have hs : (0 : ℝ) < s := by rw [hsval]; positivity
    have hs0 : s ≠ 0 := by exact_mod_cast hs.ne'
    have h := generalGaussianEntropy_variance_cover μ u hu M hM0 hM s hs0 v r hcover
    have hfrac : ((Fintype.card ι : ℝ) + r ^ 2) / (2 * s) = (Fintype.card ι : ℝ) / 2 := by
      rw [hsval, div_eq_iff (show (2 * (1 + r ^ 2 / (Fintype.card ι : ℝ))) ≠ 0 by positivity)]
      field_simp
    rw [hfrac, Real.log_mul (by positivity : (2 * Real.pi : ℝ) ≠ 0) hs.ne', hsval] at h
    linarith

/-- A finite almost-everywhere cover supplies its own bounded-centre budget. -/
theorem generalGaussian_coord_budget_of_cover
    (μ : Measure Ω) (u : Ω → ι → ℝ) (v : Κ → ι → ℝ) (r : ℝ)
    (hcover : ∀ᵐ a ∂μ, ∃ b, ∑ j, (u a j - v b j) ^ 2 ≤ r ^ 2) :
    ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ 2 * r ^ 2 + 2 * ∑ b, ∑ i, (v b i) ^ 2 := by
  filter_upwards [hcover] with a ha
  obtain ⟨b, hb⟩ := ha
  intro j
  have hd := (Finset.single_le_sum (fun i _ => sq_nonneg (u a i - v b i)) (Finset.mem_univ j)).trans hb
  have hv : (v b j) ^ 2 ≤ ∑ b, ∑ i, (v b i) ^ 2 := by
    apply (Finset.single_le_sum (fun i _ => sq_nonneg (v b i)) (Finset.mem_univ j)).trans
    exact Finset.single_le_sum (fun b _ => Finset.sum_nonneg (fun i _ => sq_nonneg (v b i)))
      (Finset.mem_univ b)
  nlinarith [sq_nonneg (u a j - 2 * v b j)]

/-- Full sharp Gaussian cover inequality for arbitrary measurable laws and almost-everywhere covers. -/
theorem generalGaussianEntropy_of_log_cover [Nonempty Κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (v : Κ → ι → ℝ) (r : ℝ)
    (hcover : ∀ᵐ a ∂μ, ∃ b, ∑ j, (u a j - v b j) ^ 2 ≤ r ^ 2) :
    0 ≤ generalGaussianEntropy μ u - (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ∧
    generalGaussianEntropy μ u - (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ≤
      Real.log (Fintype.card Κ) + (Fintype.card ι : ℝ) / 2 * Real.log (1 + r ^ 2 / Fintype.card ι) ∧
    Real.log (Fintype.card Κ) + (Fintype.card ι : ℝ) / 2 * Real.log (1 + r ^ 2 / Fintype.card ι) ≤
      Real.log (Fintype.card Κ) + r ^ 2 / 2 := by
  let M := 2 * r ^ 2 + 2 * ∑ b, ∑ i, (v b i) ^ 2
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hM := generalGaussian_coord_budget_of_cover μ u v r hcover
  have hlo := generalGaussianEntropy_ge_gaussian_explicit μ u hu M hM0 hM
  have hhi := generalGaussianEntropy_log_cover_of_budget μ u hu M hM0 hM v r hcover
  have hquad := gaussian_log_radius_le_half_sq (Fintype.card ι) r
  constructor
  · linarith
  constructor <;> linarith

/-- A finite almost-everywhere cover alone proves genuine entropy integrability. -/
theorem integrable_generalGaussianDensity_mul_log_of_cover
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (v : Κ → ι → ℝ) (r : ℝ)
    (hcover : ∀ᵐ a ∂μ, ∃ b, ∑ j, (u a j - v b j) ^ 2 ≤ r ^ 2) :
    Integrable (fun x => generalGaussianDensity μ u x * Real.log (generalGaussianDensity μ u x)) :=
  integrable_generalGaussianDensity_mul_log μ u hu
    (2 * r ^ 2 + 2 * ∑ b, ∑ i, (v b i) ^ 2) (by positivity)
    (generalGaussian_coord_budget_of_cover μ u v r hcover)

end Vtlean.Finitary
