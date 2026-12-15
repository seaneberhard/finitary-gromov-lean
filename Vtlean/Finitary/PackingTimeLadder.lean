import Vtlean.Finitary.PackingUniformScale
import Vtlean.Finitary.GeometricWindow

/-! # The concrete manuscript covariance time ladder -/

namespace Vtlean.Finitary

/-- Zero-based version of the manuscript exponents `a_(i+1)`. -/
noncomputable def packingRadiusExponent (i : ℕ) : ℝ := 0.1 / (12 : ℝ) ^ i

/-- The actual radius at a ladder index. -/
noncomputable def packingLadderRadius (R : ℝ) (i : ℕ) : ℝ := R ^ packingRadiusExponent i

/-- The actual geometric time equals the sixth power of its radius. -/
noncomputable def packingLadderTime (R : ℝ) (i : ℕ) : ℝ :=
  (packingLadderRadius R i) ^ (6 : ℕ)

/-- An explicit manuscript scale constant, depending only on the window count
and the fixed absolute coefficient in the initial norm budget. -/
noncomputable def packingLadderScaleConstant (C : ℝ) (n : ℕ) : ℝ :=
  10000000000 * (C + 1) / packingRadiusExponent n

theorem packingRadiusExponent_bounds (i : ℕ) :
    0 < packingRadiusExponent i ∧ packingRadiusExponent i ≤ 0.1 := by
  have hp : 1 ≤ (12 : ℝ) ^ i := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 12)
  dsimp only [packingRadiusExponent]
  refine ⟨by positivity, ?_⟩
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 12 ^ i)).mpr
  linarith

theorem packingRadiusExponent_antitone : Antitone packingRadiusExponent := by
  intro i j hij
  dsimp only [packingRadiusExponent]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) hij)

/-- The standard `L≥C_n(K+log(dL)+1)` hypothesis supplies the ladder's absolute
scale budget, with no extra degree dependence in `C_n`. -/
theorem packing_ladder_scale_of_log_radius {C K H L : ℝ} (hC : 1 ≤ C)
    (hK : 1 ≤ K) (hH : 0 ≤ H) (n : ℕ)
    (hscale : packingLadderScaleConstant C n * (K + H + 1) ≤ L) :
    10000000000 * (C + K + H + 1) ≤ packingRadiusExponent n * L := by
  have ha := (packingRadiusExponent_bounds n).1
  have h := mul_le_mul_of_nonneg_left hscale ha.le
  dsimp only [packingLadderScaleConstant] at h
  have heq : packingRadiusExponent n *
      (10000000000 * (C + 1) / packingRadiusExponent n * (K + H + 1)) =
      10000000000 * (C + 1) * (K + H + 1) := by field_simp
  rw [heq] at h
  nlinarith

theorem packingLadderTime_zero {R : ℝ} (hR : 0 ≤ R) :
    packingLadderTime R 0 = R ^ (0.6 : ℝ) := by
  dsimp only [packingLadderTime, packingLadderRadius, packingRadiusExponent]
  rw [pow_zero, div_one, ← Real.rpow_natCast, ← Real.rpow_mul hR]
  norm_num

/-- The lower endpoint of each window is exactly the square root of its
radius; no rounding or replacement time is introduced. -/
theorem packingLadderTime_succ {R : ℝ} (hR : 0 ≤ R) (i : ℕ) :
    packingLadderTime R (i + 1) = Real.sqrt (packingLadderRadius R i) := by
  dsimp only [packingLadderTime, packingLadderRadius, packingRadiusExponent]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR, Real.sqrt_eq_rpow, ← Real.rpow_mul hR]
  congr 1
  rw [pow_succ]
  field_simp
  ring

/-- The smallest ladder exponent supplies the same logarithmic budget at all
indices, including the final endpoint used to select a window. -/
theorem packing_ladder_scale_uniform {R d C K : ℝ} (hR : 1 ≤ R)
    {n i : ℕ} (hi : i ≤ n)
    (hscale : 10000000000 * (C + K + Real.log (d * Real.log R) + 1) ≤
      packingRadiusExponent n * Real.log R) :
    10000000000 * (C + K + Real.log (d * Real.log R) + 1) ≤
      packingRadiusExponent i * Real.log R :=
  hscale.trans (mul_le_mul_of_nonneg_right (packingRadiusExponent_antitone hi) (Real.log_nonneg hR))

/-- The entire real time ladder lies in `[2,time 0]` under the manuscript
scale condition. -/
theorem packing_ladder_time_bounds {R d r C K : ℝ}
    (hR : 1 ≤ R) (hL : 1 ≤ Real.log R) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (hrub : r ≤ 10 * d * Real.log R)
    {n : ℕ} (hscale : 10000000000 * (C + K + Real.log (d * Real.log R) + 1) ≤
      packingRadiusExponent n * Real.log R) :
    ∀ i ≤ n, 2 ≤ packingLadderTime R i ∧ packingLadderTime R i ≤ packingLadderTime R 0 := by
  intro i hi
  obtain ⟨ha, haub⟩ := packingRadiusExponent_bounds i
  have hρ : 1 ≤ packingLadderRadius R i := Real.one_le_rpow hR ha.le
  have hρp : 0 < packingLadderRadius R i := by linarith
  obtain ⟨_, hlogK, _⟩ := packing_manuscript_log_scale hR hL hd hr hC hK ha haub hrub
    (packing_ladder_scale_uniform hR hi hscale)
  have hρtwo : 2 ≤ packingLadderRadius R i := by
    change 14000 * K ≤ Real.log (packingLadderRadius R i) at hlogK
    linarith [Real.log_le_sub_one_of_pos hρp]
  refine ⟨?_, ?_⟩
  · apply hρtwo.trans
    change packingLadderRadius R i ≤ (packingLadderRadius R i) ^ (6 : ℕ)
    calc packingLadderRadius R i = (packingLadderRadius R i) ^ (1 : ℕ) := by simp
      _ ≤ (packingLadderRadius R i) ^ (6 : ℕ) := pow_le_pow_right₀ hρ (by norm_num)
  · apply pow_le_pow_left₀ (by positivity : 0 ≤ packingLadderRadius R i)
    exact Real.rpow_le_rpow_of_exponent_le hR (packingRadiusExponent_antitone (Nat.zero_le i))

end Vtlean.Finitary
