import Vtlean.Finitary.MultiscalePotential

/-! # Rank-dependent word budgets and collision powers -/

namespace Vtlean.Finitary

/-- The reference window factor separates into a constant and a degree power. -/
theorem multiscale_reference_factorization {d : ℝ} (hd : 0 < d) (t : ℝ) :
    (20480 * d) ^ t * d = (20480 : ℝ) ^ t * d ^ (1 + t) := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 20480) hd.le,
    Real.rpow_add hd, Real.rpow_one]
  ring

/-- A running outer degree at most `2d` has its actual window factor at most
the reference factor used in the potential. -/
theorem multiscale_running_window_le_reference {d e t : ℝ}
    (he : 0 ≤ e) (hemax : e ≤ 2 * d) (ht : 0 ≤ t) :
    (10240 * e) ^ t ≤ (20480 * d) ^ t := by
  apply Real.rpow_le_rpow (by positivity) _ ht
  linarith

/-- One small fixed θ makes every rank-dependent word budget admissible. -/
theorem multiscale_rank_budget_bounds {d A θ t D : ℝ}
    (hd : 1 ≤ d) (hA : 1 ≤ A) (hθ : 0 < θ) (hθmax : θ ≤ 0.00000001)
    (ht : 0 ≤ t) (hD : 1 ≤ D) (hDmax : D ≤ 40960 * d) :
    0 < multiscaleBudget θ ((20480 * d) ^ t) (A * d) D ∧
      multiscaleBudget θ ((20480 * d) ^ t) (A * d) D ≤ 0.001 := by
  have hdp : 0 < d := by linarith
  have hAp : 0 < A := by linarith
  have hK : 1 ≤ (20480 * d) ^ t := Real.one_le_rpow (by linarith) ht
  have hden : 0 < (20480 * d) ^ t * (A * d) := by positivity
  refine ⟨div_pos (mul_pos hθ (by linarith)) hden, ?_⟩
  apply (div_le_iff₀ hden).mpr
  have hnum := mul_le_mul_of_nonneg_left hDmax hθ.le
  have hcoef := mul_le_mul_of_nonneg_right hθmax hdp.le
  have hAd : d ≤ A * d := by nlinarith
  have hdenlow : d ≤ (20480 * d) ^ t * (A * d) := by
    have h := mul_le_mul_of_nonneg_right hK (mul_pos hAp hdp).le
    nlinarith only [h, hAd]
  norm_num at hcoef ⊢
  nlinarith only [hnum, hcoef, hdenlow, hd]

/-- The selected rank pays a linear fraction of the original logarithmic
radius, with only the reference degree power in the denominator. -/
theorem multiscale_rank_budget_log_lower {d A θ t D L L' : ℝ}
    (hd : 1 ≤ d) (hA : 0 < A) (hθ : 0 ≤ θ) (hD : 0 ≤ D)
    (_hL : 0 ≤ L) (hL' : L / 2 ≤ L') :
    θ * D * L / (2 * A * (20480 : ℝ) ^ t * d ^ (1 + t)) ≤
      multiscaleBudget θ ((20480 * d) ^ t) (A * d) D * L' := by
  have hdp : 0 < d := by linarith
  have hκ : 0 ≤ multiscaleBudget θ ((20480 * d) ^ t) (A * d) D := by
    dsimp only [multiscaleBudget]
    positivity
  have h := mul_le_mul_of_nonneg_left hL' hκ
  apply le_trans ?_ h
  dsimp only [multiscaleBudget]
  have hfactor := multiscale_reference_factorization hdp t
  have heq : (20480 * d) ^ t * (A * d) = A * ((20480 : ℝ) ^ t * d ^ (1 + t)) := by
    rw [← hfactor]
    ring
  rw [heq]
  exact le_of_eq (by ring)

/-- The collision power supplies the required quadratic rank threshold.
Only a linear rank bound is needed; the exponent is allowed to approach 2. -/
theorem multiscale_rank_collision_power {d D M b u z α : ℝ}
    (hd : 1 ≤ d) (hD : 1 ≤ D) (hM : 1 ≤ M) (hb : 0 < b) (hu : 1 ≤ u)
    (hα : 1 ≤ α) (hαmax : α < 2) (hDmax : D ≤ M * d)
    (hcoef : 2001 * M ^ 2 ≤ b * u)
    (hz : u * D * d ^ (2 / α - 1) ≤ z) :
    2001 * D ^ 2 ≤ b * z ^ α := by
  have hdp : 0 < d := by linarith
  have hDp : 0 < D := by linarith
  have hMp : 0 < M := by linarith
  have hαp : 0 < α := by linarith
  have hDz := Real.rpow_le_rpow hDp.le hDmax (by linarith : 0 ≤ 2 - α)
  rw [Real.mul_rpow hMp.le hdp.le] at hDz
  have hMpow : M ^ (2 - α) ≤ M ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  rw [Real.rpow_two] at hMpow
  have hDsq : D ^ 2 ≤ M ^ 2 * (D ^ α * d ^ (2 - α)) := by
    calc
      _ = D ^ α * D ^ (2 - α) := by rw [← Real.rpow_add hDp]; norm_num
      _ ≤ D ^ α * (M ^ (2 - α) * d ^ (2 - α)) :=
        mul_le_mul_of_nonneg_left hDz (Real.rpow_nonneg hDp.le _)
      _ ≤ D ^ α * (M ^ 2 * d ^ (2 - α)) := by gcongr
      _ = _ := by ring
  have hbase : 0 ≤ u * D * d ^ (2 / α - 1) := by positivity
  have hpower := Real.rpow_le_rpow hbase hz hαp.le
  rw [Real.mul_rpow (mul_nonneg (by linarith : 0 ≤ u) hDp.le)
      (Real.rpow_nonneg hdp.le _), Real.mul_rpow (by linarith : 0 ≤ u) hDp.le,
    ← Real.rpow_mul hdp.le] at hpower
  have heq : (2 / α - 1) * α = 2 - α := by field_simp
  rw [heq] at hpower
  have hupow : u ≤ u ^ α := by
    calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hu hα
  have hcoef' : 2001 * M ^ 2 ≤ b * u ^ α :=
    hcoef.trans (mul_le_mul_of_nonneg_left hupow hb.le)
  calc
    _ ≤ 2001 * (M ^ 2 * (D ^ α * d ^ (2 - α))) := by gcongr
    _ = (2001 * M ^ 2) * (D ^ α * d ^ (2 - α)) := by ring
    _ ≤ (b * u ^ α) * (D ^ α * d ^ (2 - α)) :=
      mul_le_mul_of_nonneg_right hcoef' (by positivity)
    _ = b * (u ^ α * D ^ α * d ^ (2 - α)) := by ring
    _ ≤ b * z ^ α := mul_le_mul_of_nonneg_left hpower hb.le

end Vtlean.Finitary
