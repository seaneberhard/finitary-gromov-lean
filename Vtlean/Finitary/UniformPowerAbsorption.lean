import Vtlean.Finitary.MultiscaleGrowthInversion

/-! # Explicit uniform thresholds for absorbing positive power coefficients -/

namespace Vtlean.Finitary

/-- A single explicit threshold absorbs a positive lower-bound coefficient
into any positive exponent gap, uniformly over the original real exponent. -/
theorem exists_uniform_lower_power_threshold {b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ a : ℝ,
      L ^ a ≤ b * L ^ (a + q) := by
  let T := (1 / b) ^ (1 / q)
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro L hL a
  have hLone : 1 ≤ L := (le_max_left 1 T).trans hL
  have hLp : 0 < L := by linarith
  have hTL : T ≤ L := (le_max_right 1 T).trans hL
  have hT : 0 ≤ T := Real.rpow_nonneg (by positivity : 0 ≤ 1 / b) _
  have hroot : T ^ q = 1 / b := by
    dsimp only [T]
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / b)]
    have hcancel : (1 / q) * q = 1 := by field_simp
    rw [hcancel, Real.rpow_one]
  have hpow : 1 / b ≤ L ^ q := by
    simpa only [hroot] using Real.rpow_le_rpow hT hTL hq.le
  have hcoef : 1 ≤ b * L ^ q := by
    calc
      _ = b * (1 / b) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hb.le
  calc
    _ = 1 * L ^ a := (one_mul _).symm
    _ ≤ (b * L ^ q) * L ^ a :=
      mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hLp.le _)
    _ = b * L ^ (a + q) := by rw [Real.rpow_add hLp]; ring

/-- The same threshold argument absorbs any positive upper-bound coefficient. -/
theorem exists_uniform_upper_power_threshold {C q : ℝ} (hC : 0 < C) (hq : 0 < q) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ a : ℝ,
      C * L ^ a ≤ L ^ (a + q) := by
  obtain ⟨L₀, hL₀, hbound⟩ := exists_uniform_lower_power_threshold
    (b := 1 / C) (by positivity) hq
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL a
  have h := mul_le_mul_of_nonneg_left (hbound L hL a) hC.le
  have hcancel : C * ((1 / C) * L ^ (a + q)) = L ^ (a + q) := by field_simp
  simpa only [hcancel] using h

/-- Every positive target error admits a smaller error in the proved `(0,1)`
growth range, with a strictly positive exponent gap left for coefficient removal. -/
theorem exists_inner_growth_parameter {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < η := by
  refine ⟨min (η / 2) 0.5, lt_min (by positivity) (by norm_num), ?_, ?_⟩
  · exact (min_le_right _ _).trans_lt (by norm_num)
  · exact (min_le_left _ _).trans_lt (by linarith)

end Vtlean.Finitary
