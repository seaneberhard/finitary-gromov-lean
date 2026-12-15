import Vtlean.Finitary.MultiscaleLogAbsorption
import Vtlean.Finitary.MultiscaleRankScale
import Vtlean.Finitary.OriginalMetricWordScale
import Vtlean.Finitary.PackingTimeLadder

/-! # Uniform running-state scales for multiscale degree induction -/

namespace Vtlean.Finitary

/-- One constant depending only on the induction data supplies every analytic,
word and rank-collision scale, uniformly over all running states and every
larger original log radius. The rank enters only after analytic selection. -/
theorem exists_multiscale_induction_scale {α A θ b : ℝ}
    (hα : 1 ≤ α) (hαmax : α < 2) (hA : 1 ≤ A)
    (hθ : 0 < θ) (hθmax : θ ≤ 0.00000001) (hb : 0 < b)
    (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 200000 ≤ C ∧ ∀ d L e L' D : ℝ,
      1 ≤ d → C * d ^ (2 / α + 1 / (n : ℝ)) ≤ L →
      1 ≤ e → e ≤ 2 * d → 0.99 * L ≤ L' → L' ≤ L →
      1 ≤ D → D ≤ 20480 * e →
      let K₀ := (20480 * d) ^ (1 / (n : ℝ))
      let κ := multiscaleBudget θ K₀ (A * d) D
      0 < κ ∧ κ ≤ 0.001 ∧ 100000 ≤ L' ∧
      packingLadderScaleConstant 10240 n *
        ((10240 * e) ^ (1 / (n : ℝ)) + Real.log (e * L') + 1) ≤ L' ∧
      (2000000 / packingRadiusExponent n) * Real.log (e * L') ^ 2 ≤ κ * L' ∧
      2001 * D ^ 2 ≤ b * (packingRadiusExponent n * κ * L' / 10000) ^ α := by
  let t : ℝ := 1 / (n : ℝ)
  let p := 2 / α + t
  let q := 1 + t
  let a := packingRadiusExponent n
  let c := (20480 : ℝ) ^ t
  let P := packingLadderScaleConstant 10240 n
  have ht : 0 < t := by dsimp only [t]; positivity
  have hαp : 0 < α := by linarith
  have hp1 : 1 < p := by
    have h : 1 < 2 / α := (one_lt_div hαp).mpr hαmax
    dsimp only [p]; linarith
  have hq : 0 < q := by dsimp only [q]; linarith
  have hqp : q < p := by
    have h : 1 < 2 / α := (one_lt_div hαp).mpr hαmax
    dsimp only [q, p]; linarith
  have ha : 0 < a := (packingRadiusExponent_bounds n).1
  have hc : 0 < c := by dsimp only [c]; positivity
  have hP : 0 < P := by dsimp only [P, packingLadderScaleConstant]; positivity
  let B := max (12 * P) (36000000 * A * c / (a * θ))
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < 12 * P) (le_max_left _ _)
  obtain ⟨C₀, _hC₀, habsorb⟩ := exists_uniform_squared_log_absorption hq hqp hB
  let u := 1 + 2001 * (40960 : ℝ) ^ 2 / b
  have hu : 1 ≤ u := by
    have h : 0 ≤ 2001 * (40960 : ℝ) ^ 2 / b := by positivity
    dsimp only [u]; linarith only [h]
  let C := max C₀ (max 200000 (max (4 * P * c) (u * 20000 * A * c / (a * θ))))
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hCbig : 200000 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCK : 4 * P * c ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCcol : u * 20000 * A * c / (a * θ) ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hCbig, ?_⟩
  intro d L e L' D hd hscale he hemax hL'low hL'high hD hDmax
  dsimp only
  let κ := multiscaleBudget θ ((20480 * d) ^ t) (A * d) D
  have hdp : 0 < d := by linarith
  have hAp : 0 < A := by linarith
  have hdPow : 1 ≤ d ^ p := Real.one_le_rpow hd (by linarith : 0 ≤ p)
  have hCL : C ≤ L := by nlinarith only [hscale, hdPow, hCbig]
  have hL : 2 ≤ L := by linarith
  have hLj : 100000 ≤ L' := by nlinarith only [hL'low, hCL, hCbig]
  have hLjhalf : L / 2 ≤ L' := by nlinarith only [hL'low, hL]
  have hLp : 0 < L := by linarith
  have hdL : d ≤ L := by
    have hdle : d ≤ d ^ p := by
      calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd hp1.le
    have hdscale : d ^ p ≤ C * d ^ p := by nlinarith only [hCbig, hdPow]
    exact hdle.trans (hdscale.trans hscale)
  have hDmax' : D ≤ 40960 * d := by linarith only [hDmax, hemax]
  obtain ⟨hκ, hκmax⟩ := multiscale_rank_budget_bounds hd hA hθ hθmax ht.le hD hDmax'
  have hlog := running_log_degree_radius_bound hd hL hdL he hemax (by linarith) hL'high
  have habs : B * d ^ q * (Real.log L + 1) ^ 2 ≤ L :=
    habsorb d L hd ((mul_le_mul_of_nonneg_right hC₀C (Real.rpow_nonneg hdp.le _)).trans hscale)
  have hdq : 1 ≤ d ^ q := Real.one_le_rpow hd hq.le
  have hlogs : 1 ≤ Real.log L + 1 := by linarith [Real.log_nonneg (by linarith : 1 ≤ L)]
  have hBlog : 12 * P ≤ B := le_max_left _ _
  have hBword : 36000000 * A * c / (a * θ) ≤ B := le_max_right _ _
  have hPlog : 12 * P * (Real.log L + 1) ^ 2 ≤ L := by
    have hBd : 12 * P ≤ B * d ^ q := by nlinarith only [hBlog, hdq, hB]
    exact (mul_le_mul_of_nonneg_right hBd (sq_nonneg _)).trans habs
  have hlogcost : P * (Real.log (e * L') + 1) ≤ L / 4 := by
    have h := mul_le_mul_of_nonneg_left hlog.2 hP.le
    have hsq : Real.log L + 1 ≤ (Real.log L + 1) ^ 2 := by nlinarith only [hlogs]
    have hs := mul_le_mul_of_nonneg_left hsq hP.le
    nlinarith only [h, hs, hPlog]
  have hKcost : P * (10240 * e) ^ t ≤ L / 4 := by
    have hK := multiscale_running_window_le_reference (by linarith : 0 ≤ e) hemax ht.le
    have hfactor : (20480 * d) ^ t = c * d ^ t :=
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 20480) hdp.le
    have hdt : d ^ t ≤ d ^ p := Real.rpow_le_rpow_of_exponent_le hd (by
      have h : 0 < 2 / α := by positivity
      dsimp only [p]; linarith only [h])
    have hK' : (20480 * d) ^ t ≤ c * d ^ p := by
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left hdt hc.le
    have h := mul_le_mul_of_nonneg_left (hK.trans hK') hP.le
    have hcost := mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg hdp.le p)
    nlinarith only [h, hcost, hscale]
  have hanalytic : P * ((10240 * e) ^ t + Real.log (e * L') + 1) ≤ L' := by
    nlinarith only [hKcost, hlogcost, hLjhalf]
  have hκlower := multiscale_rank_budget_log_lower hd hAp hθ.le (by linarith : 0 ≤ D)
    hLp.le hLjhalf (t := t)
  have hlogSq : Real.log (e * L') ^ 2 ≤ 9 * (Real.log L + 1) ^ 2 := by
    have hsq := pow_le_pow_left₀ hlog.1 (by linarith [hlog.2] :
      Real.log (e * L') ≤ 3 * (Real.log L + 1)) 2
    nlinarith only [hsq]
  have hwordcoef : 18000000 / a ≤ θ * B / (2 * A * c) := by
    have hb := (div_le_iff₀ (mul_pos ha hθ)).mp hBword
    apply (div_le_div_iff₀ ha (by positivity : 0 < 2 * A * c)).mpr
    nlinarith only [hb]
  have hcancel : θ / (2 * A * c * d ^ q) * (B * d ^ q * (Real.log L + 1) ^ 2) =
      θ * B / (2 * A * c) * (Real.log L + 1) ^ 2 := by
    field_simp
  have hword : (2000000 / a) * Real.log (e * L') ^ 2 ≤ κ * L' := by
    calc
      _ ≤ (2000000 / a) * (9 * (Real.log L + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hlogSq (by positivity)
      _ = (18000000 / a) * (Real.log L + 1) ^ 2 := by ring
      _ ≤ θ * B / (2 * A * c) * (Real.log L + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hwordcoef (sq_nonneg _)
      _ = θ / (2 * A * c * d ^ q) * (B * d ^ q * (Real.log L + 1) ^ 2) := hcancel.symm
      _ ≤ θ / (2 * A * c * d ^ q) * L :=
        mul_le_mul_of_nonneg_left habs (by positivity)
      _ ≤ θ * D * L / (2 * A * c * d ^ q) := by
        have hDL := mul_le_mul_of_nonneg_right hD hLp.le
        have hnum : θ * L ≤ θ * D * L := by
          have h := mul_le_mul_of_nonneg_left hDL hθ.le
          nlinarith only [h]
        calc
          _ = θ * L / (2 * A * c * d ^ q) := by ring
          _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ _ := hκlower
  have hpdecomp : p = q + (2 / α - 1) := by dsimp only [p, q]; ring
  have hcoef : u ≤ a * θ * C / (20000 * A * c) := by
    have h := (div_le_iff₀ (mul_pos ha hθ)).mp hCcol
    apply (le_div_iff₀ (by positivity : 0 < 20000 * A * c)).mpr
    nlinarith only [h]
  have hbudget : θ * D * (C * d ^ p) / (2 * A * c * d ^ q) ≤ κ * L' :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by positivity))
      (by positivity)).trans hκlower
  have hcollisionEq : a / 10000 * (θ * D * (C * d ^ p) / (2 * A * c * d ^ q)) =
      (a * θ * C / (20000 * A * c)) * D * d ^ (2 / α - 1) := by
    rw [hpdecomp, Real.rpow_add hdp]
    field_simp
    norm_num
  have hz : u * D * d ^ (2 / α - 1) ≤ a * κ * L' / 10000 := by
    calc
      _ ≤ (a * θ * C / (20000 * A * c)) * D * d ^ (2 / α - 1) := by gcongr
      _ = _ := hcollisionEq.symm
      _ ≤ a / 10000 * (κ * L') := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  have hcu : 2001 * (40960 : ℝ) ^ 2 ≤ b * u := by
    dsimp only [u]
    have h := div_mul_cancel₀ (2001 * (40960 : ℝ) ^ 2) hb.ne'
    nlinarith only [h, hb]
  have hcollision := multiscale_rank_collision_power hd hD (by norm_num : (1 : ℝ) ≤ 40960)
    hb hu hα hαmax hDmax' hcu hz
  exact ⟨hκ, hκmax, hLj, hanalytic, hword, hcollision⟩

/-- The same uniform constant supplies the literal floored generator-reduction
budget and an admissible actual collision radius, as well as both manuscript
scales and its quadratic rank threshold. -/
theorem exists_multiscale_induction_radius_scale {α A θ b : ℝ}
    (hα : 1 ≤ α) (hαmax : α < 2) (hA : 1 ≤ A)
    (hθ : 0 < θ) (hθmax : θ ≤ 0.00000001) (hb : 0 < b)
    (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 200000 ≤ C ∧ ∀ d L R e D : ℝ,
      1 ≤ d → C * d ^ (2 / α + 1 / (n : ℝ)) ≤ L → 1 ≤ R →
      1 ≤ e → e ≤ 2 * d → 0.99 * L ≤ Real.log R → Real.log R ≤ L →
      1 ≤ D → D ≤ 20480 * e →
      let κ := multiscaleBudget θ ((20480 * d) ^ (1 / (n : ℝ))) (A * d) D
      let r := R ^ (packingRadiusExponent n * κ / 100 / 100)
      0 < κ ∧ κ ≤ 0.001 ∧ 100000 ≤ Real.log R ∧
      packingLadderScaleConstant 10240 n *
        ((10240 * e) ^ (1 / (n : ℝ)) + Real.log (e * Real.log R) + 1) ≤ Real.log R ∧
      (2000000 / packingRadiusExponent n) * Real.log (e * Real.log R) ^ 2 ≤ κ * Real.log R ∧
      dyadicAnnuli R e + 1 ≤ ⌊R⌋₊ ∧ 1 < r ∧ r ≤ R ^ (0.4 : ℝ) ∧
      2001 * D ^ 2 ≤ b * (Real.log r) ^ α := by
  obtain ⟨C, hC, hscale⟩ := exists_multiscale_induction_scale hα hαmax hA hθ hθmax hb n hn
  refine ⟨C, hC, ?_⟩
  intro d L R e D hd hL hR he hemax hloglo hloghi hD hDmax
  dsimp only
  obtain ⟨hκ, hκmax, hlog, hanalytic, hword, hcollision⟩ :=
    hscale d L e (Real.log R) D hd hL he hemax hloglo hloghi hD hDmax
  let κ := multiscaleBudget θ ((20480 * d) ^ (1 / (n : ℝ))) (A * d) D
  obtain ⟨ha, haub⟩ := packingRadiusExponent_bounds n
  obtain ⟨hω, hωmax, hlin⟩ := original_metric_word_scale_of_squared_log he hlog ha haub hκ hκmax hword
  obtain ⟨hm, _, _, _⟩ := original_metric_word_budgets hR he hlog hω hωmax hlin
  have hgen : dyadicAnnuli R e + 1 ≤ ⌊R⌋₊ := by
    apply Nat.le_floor
    exact hm.trans (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hR (by linarith :
        packingRadiusExponent n * κ / 100 / 100 ≤ 1))
  have hR1 : 1 < R := (Real.log_pos_iff (by linarith : 0 ≤ R)).mp (by linarith)
  have hr : 1 < R ^ (packingRadiusExponent n * κ / 100 / 100) :=
    Real.one_lt_rpow hR1 (by positivity)
  have hsmall : R ^ (packingRadiusExponent n * κ / 100 / 100) ≤ R ^ (0.4 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hR
    have h := mul_le_mul haub hκmax hκ.le (by norm_num : (0 : ℝ) ≤ 0.1)
    nlinarith only [h]
  have hlogr : Real.log (R ^ (packingRadiusExponent n * κ / 100 / 100)) =
      packingRadiusExponent n * κ * Real.log R / 10000 := by
    rw [Real.log_rpow (by linarith : 0 < R)]
    ring
  exact ⟨hκ, hκmax, hlog, hanalytic, hword, hgen, hr, hsmall, by rwa [hlogr]⟩

/-- An actual growth lower bound at the chosen collision radius gives the
exponential lower-ball hypothesis used by the constructed group reduction. -/
theorem multiscale_lower_ball_of_log_growth {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) {r D b α : ℝ}
    (hthreshold : 2001 * D ^ 2 ≤ b * (Real.log r) ^ α)
    (hgrowth : b * (Real.log r) ^ α ≤ Real.log ((wordBall S ⌊r⌋₊).card : ℝ)) :
    Real.exp (2001 * D ^ 2) ≤ ((wordBall S ⌊r⌋₊).card : ℝ) := by
  have hcard : (0 : ℝ) < (wordBall S ⌊r⌋₊).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, wordBall_one_mem S _⟩
  simpa only [Real.exp_log hcard] using Real.exp_le_exp.mpr (hthreshold.trans hgrowth)

end Vtlean.Finitary
