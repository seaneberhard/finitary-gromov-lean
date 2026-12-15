import Vtlean.Finitary.GaussianWideEnvelope
import Vtlean.Finitary.GaussianIntegrationByParts

/-! # Uniform spatial domination along finite Gaussian interpolation

An explicit squared-mean budget controls density tails, log density, and the
pointwise time derivative on any bounded interval of interpolation times.
-/
namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- A finite budget bounds all affine means on a bounded time interval. -/
theorem gaussianInterpolationCentres_sq_le_budget (u v : Ω → ι → ℝ) (T s : ℝ)
    (hs : |s| ≤ T) (a : Ω) (j : ι) :
    gaussianInterpolationCentres u v s a j ^ 2 ≤
      ∑ b, ∑ i, (2 * u b i ^ 2 + 2 * T ^ 2 * v b i ^ 2) := by
  have hs2 : s ^ 2 ≤ T ^ 2 := by
    have hT : 0 ≤ T + |s| := by linarith [abs_nonneg s]
    nlinarith [sq_abs s, mul_nonneg (sub_nonneg.mpr hs) hT]
  have hloc : (u a j + s * v a j) ^ 2 ≤ 2 * u a j ^ 2 + 2 * T ^ 2 * v a j ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hs2 (sq_nonneg (v a j))
    nlinarith [sq_nonneg (u a j - s * v a j)]
  have hsum : 2 * u a j ^ 2 + 2 * T ^ 2 * v a j ^ 2 ≤
      ∑ b, ∑ i, (2 * u b i ^ 2 + 2 * T ^ 2 * v b i ^ 2) := by
    apply (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_univ j)).trans
    exact Finset.single_le_sum (f := fun b => ∑ i, (2 * u b i ^ 2 + 2 * T ^ 2 * v b i ^ 2))
      (fun b _ => Finset.sum_nonneg (fun i _ => by positivity)) (Finset.mem_univ a)
  exact hloc.trans hsum

/-- A bounded mean budget gives a uniform quadratic bound on the logarithm. -/
theorem abs_log_gaussianMixtureDensity_add_one_le_radius
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (a : Ω) (ha : 0 < w a) (M : ℝ) (hM : ∀ b j, u b j ^ 2 ≤ M) (x : ι → ℝ) :
    |Real.log (gaussianMixtureDensity w u x) + 1| ≤
      |Real.log (w a)| + (Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi))⁻¹| +
      (Fintype.card ι : ℝ) * M +
      |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)| + 1 + ∑ j, x j ^ 2 := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hlog : |Real.log (coordinateGaussianDensity (u a) x)| ≤
      (Fintype.card ι : ℝ) * |Real.log c| + ∑ j, x j ^ 2 + (Fintype.card ι : ℝ) * M := by
    rw [log_coordinateGaussianDensity]
    calc
      _ ≤ ∑ j, |Real.log c - (x j - u a j) ^ 2 / 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (|Real.log c| + x j ^ 2 + M) := by
        apply Finset.sum_le_sum
        intro j _
        have hr : (x j - u a j) ^ 2 / 2 ≤ x j ^ 2 + M := by
          nlinarith [sq_nonneg (x j + u a j), hM a j]
        calc
          _ ≤ |Real.log c| + |(x j - u a j) ^ 2 / 2| := abs_sub _ _
          _ ≤ _ := by
            rw [abs_of_nonneg (show 0 ≤ (x j - u a j) ^ 2 / 2 by positivity)]
            linarith
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hlo : Real.log (w a) + Real.log (coordinateGaussianDensity (u a) x) ≤
      Real.log (gaussianMixtureDensity w u x) := by
    rw [← Real.log_mul ha.ne' (coordinateGaussianDensity_pos _ _).ne']
    exact Real.log_le_log (mul_pos ha (coordinateGaussianDensity_pos _ _))
      (Finset.single_le_sum (fun b _ => mul_nonneg (hw b) (coordinateGaussianDensity_pos _ _).le)
        (Finset.mem_univ a))
  have hhi : Real.log (gaussianMixtureDensity w u x) ≤ Real.log (c ^ Fintype.card ι) :=
    Real.log_le_log (gaussianMixtureDensity_pos w u hw hs x) (gaussianMixtureDensity_le_ceiling w u hw hs x)
  have hm : |Real.log (gaussianMixtureDensity w u x)| ≤
      |Real.log (w a)| + |Real.log (coordinateGaussianDensity (u a) x)| + |Real.log (c ^ Fintype.card ι)| := by
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (Real.log (w a)), neg_abs_le (Real.log (coordinateGaussianDensity (u a) x)),
        abs_nonneg (Real.log (c ^ Fintype.card ι))]
    · linarith [le_abs_self (Real.log (c ^ Fintype.card ι)), abs_nonneg (Real.log (w a)),
        abs_nonneg (Real.log (coordinateGaussianDensity (u a) x))]
  have h := abs_add_le (Real.log (gaussianMixtureDensity w u x)) 1
  simp only [abs_one] at h
  dsimp [c] at hlog hm
  linarith

/-- The actual continuity-equation derivative has a uniform linear-radius
factor multiplying a wide Gaussian tail. -/
theorem abs_gaussianMixture_timeDerivative_le_wideEnvelope
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ a j, u a j ^ 2 ≤ M) (x : ι → ℝ) :
    |-∑ j, gaussianMixtureFluxDerivative w u v x j| ≤
      (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (M / 2)) ^ Fintype.card ι) *
      (∑ a, ∑ j, w a * |v a j|) * (2 + M + ∑ j, x j ^ 2) * gaussianWideEnvelope x := by
  let C : ℝ := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (M / 2)) ^ Fintype.card ι
  let L : ℝ := 2 + M + ∑ j, x j ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hr (a : Ω) (j : ι) : |x j - u a j| ≤ L := by
    have hx : |x j| ≤ 1 + x j ^ 2 := by nlinarith [sq_nonneg (|x j| - 1), sq_abs (x j)]
    have hu : |u a j| ≤ 1 + M := by nlinarith [sq_nonneg (|u a j| - 1), sq_abs (u a j), hM a j]
    have hxs := Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
    have hab := abs_sub (x j) (u a j)
    dsimp [L]
    linarith
  have hterm (a : Ω) (j : ι) :
      |w a * coordinateGaussianDensity (u a) x * v a j * (x j - u a j)| ≤
        w a * |v a j| * C * L * gaussianWideEnvelope x := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw a), abs_of_pos (coordinateGaussianDensity_pos _ _)]
    have hd := coordinateGaussianDensity_le_wideEnvelope (u a) x M (hM a)
    calc
      _ ≤ w a * (C * gaussianWideEnvelope x) * |v a j| * L := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (hw a)) (abs_nonneg _)
        · exact hr a j
        · exact abs_nonneg _
        · exact mul_nonneg (mul_nonneg (hw a) (mul_nonneg hC (gaussianWideEnvelope_pos x).le)) (abs_nonneg _)
      _ = _ := by ring
  calc
    _ = |∑ j, ∑ a, w a * coordinateGaussianDensity (u a) x * v a j * (x j - u a j)| := by
      simp only [gaussianMixtureFluxDerivative, Finset.sum_neg_distrib, neg_neg]
    _ ≤ ∑ j, |∑ a, w a * coordinateGaussianDensity (u a) x * v a j * (x j - u a j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ∑ a, |w a * coordinateGaussianDensity (u a) x * v a j * (x j - u a j)| :=
      Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ j, ∑ a, w a * |v a j| * C * L * gaussianWideEnvelope x :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun a _ => hterm a j))
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul]
      dsimp [C, L]
      ring

/-- A genuine integrable dominating function for the pointwise entropy
integrand derivative, uniform on every bounded interpolation-time interval. -/
theorem exists_gaussianInterpolation_entropyDerivative_bound
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (T : ℝ) :
    ∃ bound : (ι → ℝ) → ℝ, Integrable bound ∧
      ∀ s, |s| ≤ T → ∀ x,
        ‖(Real.log (gaussianMixtureDensity w (gaussianInterpolationCentres u v s) x) + 1) *
          (-∑ j, gaussianMixtureFluxDerivative w (gaussianInterpolationCentres u v s) v x j)‖ ≤ bound x := by
  have hex : ∃ a, 0 < w a := by
    by_contra! h
    have hz : ∑ a, w a = 0 := Finset.sum_eq_zero (fun a _ => le_antisymm (h a) (hw a))
    linarith
  obtain ⟨a, ha⟩ := hex
  let M : ℝ := ∑ b, ∑ j, (2 * u b j ^ 2 + 2 * T ^ 2 * v b j ^ 2)
  let C : ℝ := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (M / 2)) ^ Fintype.card ι
  let B : ℝ := ∑ b, ∑ j, w b * |v b j|
  let K : ℝ := |Real.log (w a)| + (Fintype.card ι : ℝ) * |Real.log (Real.sqrt (2 * Real.pi))⁻¹| +
    (Fintype.card ι : ℝ) * M + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)| + 1
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun j _ => by positivity))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 ≤ B := Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hw b) (abs_nonneg _)))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨fun x => C * B * (gaussianWideEnvelope x *
    ((K + ∑ j, x j ^ 2) * (2 + M + ∑ j, x j ^ 2))),
    (integrable_gaussianWideEnvelope_radius_product K (2 + M)).const_mul (C * B), ?_⟩
  intro s hst x
  have hm := gaussianInterpolationCentres_sq_le_budget u v T s hst
  have hlog := abs_log_gaussianMixtureDensity_add_one_le_radius w (gaussianInterpolationCentres u v s)
    hw hs a ha M hm x
  have hder := abs_gaussianMixture_timeDerivative_le_wideEnvelope w (gaussianInterpolationCentres u v s)
    v hw M hM0 hm x
  rw [Real.norm_eq_abs, abs_mul]
  change _ ≤ C * B * (gaussianWideEnvelope x * ((K + ∑ j, x j ^ 2) * (2 + M + ∑ j, x j ^ 2)))
  calc
    _ ≤ (K + ∑ j, x j ^ 2) * (C * B * (2 + M + ∑ j, x j ^ 2) * gaussianWideEnvelope x) :=
      mul_le_mul hlog hder (abs_nonneg _) (by positivity)
    _ = _ := by ring

end Vtlean.Finitary
