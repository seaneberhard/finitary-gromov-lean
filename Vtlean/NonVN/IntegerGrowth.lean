import Vtlean.NonVN.Growth

/-!
# Explicit growth and integer word balls

The same numerical constant suffices with the unsmoothed log-log
denominator for every integer n ≥ 3.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

/-- A simple upper bound for the selected scale at the final constants. -/
private theorem scale_bound {C : ℝ} (hC : 5200000 ≤ C) :
    calibrationScale C ((1/400000)/52) ≤ 512000 * C^4 := by
  have h1 : 1 ≤ C := by linarith
  have hp := one_pos.trans_le h1
  have hw : (width C)^2 ≤ (4*C)^2 := by
    unfold width
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  unfold calibrationScale
  refine max_le ?_ (max_le ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left (le_self_pow₀ h1 (by decide : 4 ≠ 0))
      (by norm_num : (0:ℝ) ≤ 400)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · calc
      _ ≤ 32000*C^2*(4*C)^2 := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ 8000*C*(4*C)^2/((1/400000)/52) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (by norm_num)
      _ = 512000 * C^3 * 5200000 := by ring
      _ ≤ 512000 * C^3 * C := mul_le_mul_of_nonneg_left hC (by positivity)
      _ = _ := by ring

private theorem numerical_estimate :
    32^4 * exp (-9000000) ≤ growthConstant := by
  let C := exp 1200000
  let T := calibrationScale C ((1/400000)/52)
  have hc : 5200000 ≤ C := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp 1200000 (by norm_num) 2)
    norm_num [Nat.factorial]
  have ht : 0 < T := growthConstant_calibrated.T_pos
  have hp : 0 < C := exp_pos _
  have hx : 50 * 512000^2 * 32^4 ≤ exp 600000 := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp 600000 (by norm_num) 4)
    norm_num [Nat.factorial]
  have he : exp (-9000000) = 1 / (exp 600000 * C^7) := by
    rw [show (-9000000:ℝ) = -(600000 + (↑(7:ℕ) : ℝ)*1200000) by norm_num,
      exp_neg, exp_add, exp_nat_mul, one_div]
  have ht2 : T^2 ≤ (512000*C^4)^2 := pow_le_pow_left₀ ht.le (scale_bound hc) 2
  rw [he]
  change 32^4 * (1 / (exp 600000 * C^7)) ≤ (2*C/T^2)/100
  field_simp
  linarith only [ht2, mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ C^8)]

/-- A fully numerical choice of the coefficient for the smoothed bound. -/
theorem growthConstant_lower : exp (-9000000) ≤ growthConstant :=
  le_trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 32^4))
    numerical_estimate

theorem growth_explicit (S : Finset G) (hs : Subgroup.closure (S : Set G) = ⊤)
    (hg : ¬ Group.IsVirtuallyNilpotent G) (R : ℝ) (hr : 1 ≤ R) :
    exp (-9000000) * (log R)^2 / (log (exp 1 + log R))^4 ≤
      log ((ball S R).card : ℝ) :=
  (growthTerm_mono growthConstant_lower).trans (growth_at S hs hg R hr)

private theorem exp_frac_le_three : exp (17/16) ≤ 3 := by
  have h := add_one_le_exp (-(17/512 : ℝ))
  rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)] at h
  have hs : exp (17/512) ≤ 512/495 := h.trans (by norm_num)
  calc
    exp (17/16) = exp (17/512) ^ 32 := by
      rw [← exp_nat_mul]
      norm_num
    _ ≤ (512/495:ℝ)^32 := pow_le_pow_left₀ (exp_pos _).le hs _
    _ ≤ 3 := by norm_num

/-- Comparison throughout the integer range, including n = 3. -/
theorem ell_le_loglog {R : ℝ} (hr : 3 ≤ R) : ell (log R) ≤ 32 * log (log R) := by
  have hx : 17/16 ≤ log R :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (exp_frac_le_three.trans hr)
  have h1 : 1 < log R := by linarith
  have hp := one_pos.trans h1
  have he : exp 1 ≤ 3 := (exp_le_exp.mpr (by norm_num)).trans exp_frac_le_three
  have h4 : 4 ≤ log R ^ 31 :=
    le_trans (by norm_num : (4:ℝ) ≤ (17/16:ℝ)^31) (pow_le_pow_left₀ (by norm_num) hx _)
  have hu : exp 1 + log R ≤ log R ^ 32 := by
    rw [pow_succ]
    linarith only [he,h1,mul_le_mul_of_nonneg_right h4 hp.le]
  simpa [ell,log_pow] using Real.log_le_log (by positivity) hu

/-- Remove the smoothing from a growth bound at one radius. This
numerical comparison applies to both group-theoretic conclusions. -/
theorem loglog_of_growthTerm {S : Finset G} {R : ℝ} (hr : 3 ≤ R)
    (hv : growthTerm growthConstant R ≤ log ((ball S R).card : ℝ)) :
    R ^ (exp (-9000000) * log R / (log (log R))^4) ≤ ((ball S R).card : ℝ) := by
  have h1 : 1 ≤ R := by linarith
  have hx : 17/16 ≤ log R :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (exp_frac_le_three.trans hr)
  have hl : 0 < log (log R) := log_pos (by linarith)
  have hp : 0 < log R := by linarith
  have hq := ell_pos hp.le
  apply le_trans (Real.rpow_le_rpow_of_exponent_le h1 ?_)
    ((growth_iff_rpow h1).mp hv)
  change exp (-9000000) * log R / (log (log R))^4 ≤ growthConstant * log R / (ell (log R))^4
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ exp (-9000000) * log R * (32 * log (log R))^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le (ell_le_loglog hr) 4) (by positivity)
    _ = (32^4 * exp (-9000000)) * log R * log (log R)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right numerical_estimate hp.le) (by positivity)

/-- The literal unsmoothed power lower bound, uniformly for real R ≥ 3. -/
theorem nonVN_growth_loglog (S : Finset G) (hs : Subgroup.closure (S : Set G) = ⊤)
    (hg : ¬ Group.IsVirtuallyNilpotent G) (R : ℝ) (hr : 3 ≤ R) :
    R ^ (exp (-9000000) * log R / (log (log R))^4) ≤ ((ball S R).card : ℝ) :=
  loglog_of_growthTerm hr (growth_at S hs hg R (by linarith))

theorem ball_nat (S : Finset G) (n : ℕ) :
    ball S (n : ℝ) = (by
      classical
      exact (insert 1 (S ∪ S⁻¹) : Finset G) ^ n) := by
  classical
  simp [ball, alphabet]

/-- Natural word length and the usual log-log denominator. -/
theorem nonVN_growth_nat (S : Finset G) (hs : Subgroup.closure (S : Set G) = ⊤)
    (hg : ¬ Group.IsVirtuallyNilpotent G) (n : ℕ) (hn : 3 ≤ n) :
    (n:ℝ) ^ (exp (-9000000) * log n / (log (log n))^4) ≤
      ((@Finset.card G (by
        classical
        exact (insert 1 (S ∪ S⁻¹) : Finset G) ^ n)) : ℝ) := by
  rw [← ball_nat]
  exact nonVN_growth_loglog S hs hg n (by exact_mod_cast hn)

end Vtlean.NonVN
