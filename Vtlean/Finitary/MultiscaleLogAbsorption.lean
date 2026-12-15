import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform squared-log absorption above a power scale -/

namespace Vtlean.Finitary

/-- A direct global power bound for the squared logarithm, including its
constant term. No endpoint monotonicity argument is needed. -/
theorem squared_log_le_small_power {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) :
    (Real.log L + 1) ^ 2 ≤ (1 + 2 / ε) ^ 2 * L ^ ε := by
  have hLp : 0 < L := by linarith
  have hlog := Real.log_le_rpow_div hLp.le (half_pos hε)
  have hone := Real.one_le_rpow hL (half_pos hε).le
  have hsum : Real.log L + 1 ≤ (1 + 2 / ε) * L ^ (ε / 2) := by
    have heq : L ^ (ε / 2) / (ε / 2) = (2 / ε) * L ^ (ε / 2) := by ring
    rw [heq] at hlog
    nlinarith only [hlog, hone]
  have hsq := pow_le_pow_left₀ (by linarith [Real.log_nonneg hL] : 0 ≤ Real.log L + 1) hsum 2
  rw [mul_pow, ← Real.rpow_natCast (L ^ (ε / 2)) 2, ← Real.rpow_mul hLp.le] at hsq
  norm_num at hsq
  simpa only [div_mul_cancel₀ ε (by norm_num : (2 : ℝ) ≠ 0)] using hsq

/-- For every `0<q<p`, one constant absorbs a squared logarithm uniformly
over all `d≥1` and all larger `L≥C d^p`. -/
theorem exists_uniform_squared_log_absorption {p q B : ℝ}
    (hq : 0 < q) (hqp : q < p) (hB : 0 < B) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ d L : ℝ, 1 ≤ d → C * d ^ p ≤ L →
      B * d ^ q * (Real.log L + 1) ^ 2 ≤ L := by
  have hp : 0 < p := hq.trans hqp
  let ε := 1 - q / p
  have hε : 0 < ε := by
    dsimp only [ε]
    exact sub_pos.mpr ((div_lt_one hp).mpr hqp)
  let H := (1 + 2 / ε) ^ 2
  have hH : 0 < H := by dsimp only [H]; positivity
  let C := max 2 ((B * H) ^ (p / q))
  have hC : 2 ≤ C := le_max_left _ _
  have hCp : 0 < C := by linarith
  have hCpow : B * H ≤ C ^ (q / p) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (mul_pos hB hH).le _)
      (le_max_right (2 : ℝ) ((B * H) ^ (p / q))) (div_pos hq hp).le
    rw [← Real.rpow_mul (mul_pos hB hH).le] at h
    have heq : p / q * (q / p) = 1 := by field_simp
    simpa only [heq, Real.rpow_one] using h
  refine ⟨C, hC, ?_⟩
  intro d L hd hscale
  have hdp : 0 < d := by linarith
  have hd1 := Real.one_le_rpow hd hp.le
  have hL : 1 ≤ L := by nlinarith only [hscale, hC, hd1]
  have hLp : 0 < L := by linarith
  have hpower := Real.rpow_le_rpow (mul_nonneg hCp.le (Real.rpow_nonneg hdp.le _))
    hscale (div_pos hq hp).le
  rw [Real.mul_rpow hCp.le (Real.rpow_nonneg hdp.le _),
    ← Real.rpow_mul hdp.le] at hpower
  have heq : p * (q / p) = q := mul_div_cancel₀ _ hp.ne'
  rw [heq] at hpower
  have hlog := squared_log_le_small_power hL hε
  have hproduct := mul_le_mul hpower hlog (sq_nonneg (Real.log L + 1))
    (Real.rpow_nonneg hLp.le _)
  have hsum : q / p + ε = 1 := by dsimp only [ε]; ring
  rw [mul_left_comm (L ^ (q / p)) H, ← Real.rpow_add hLp, hsum, Real.rpow_one] at hproduct
  have hcoef := mul_le_mul_of_nonneg_right hCpow
    (mul_nonneg (Real.rpow_nonneg hdp.le q) (sq_nonneg (Real.log L + 1)))
  have hresult : H * (B * d ^ q * (Real.log L + 1) ^ 2) ≤ H * L := by
    nlinarith only [hproduct, hcoef]
  exact (mul_le_mul_iff_right₀ hH).mp (by simpa only [mul_comm H] using hresult)

/-- Running degrees and log radii give a common original-log ceiling. -/
theorem running_log_degree_radius_bound {d L e L' : ℝ}
    (_hd : 1 ≤ d) (hL : 2 ≤ L) (hdL : d ≤ L)
    (he : 1 ≤ e) (hemax : e ≤ 2 * d) (hL' : 1 ≤ L') (hL'max : L' ≤ L) :
    0 ≤ Real.log (e * L') ∧ Real.log (e * L') + 1 ≤ 3 * (Real.log L + 1) := by
  have hLp : 0 < L := by linarith
  have hep : 0 < e := by linarith
  have hL'p : 0 < L' := by linarith
  have hprod : e * L' ≤ 2 * L ^ 2 := by
    have h := mul_le_mul (hemax.trans (mul_le_mul_of_nonneg_left hdL (by norm_num)))
      hL'max hL'p.le (by linarith : 0 ≤ 2 * L)
    nlinarith only [h]
  have hlog := Real.log_le_log (mul_pos hep hL'p) hprod
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ hLp.ne'), Real.log_pow] at hlog
  norm_num at hlog
  have htwo : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) hL
  exact ⟨Real.log_nonneg (by nlinarith), by linarith⟩

end Vtlean.Finitary
