import Vtlean.Finitary.MultiscaleInductionScale
import Vtlean.Finitary.RegularMultiscaleReduction

/-! # An actual multiscale reduction under the degree-induction power scale -/

namespace Vtlean.Finitary

/-- A single constant, chosen before the group, generating set and running
state, pays every scale and lower-ball input of actual multiscale reduction.
The only growth lower bound is the exponent induction hypothesis, uniformly
over admissible collision radii for the running generating set. -/
theorem exists_uniform_multiscale_induction_reduction {α A θ b : ℝ}
    (hα : 1 ≤ α) (hαmax : α < 2) (hA : 1 ≤ A)
    (hθ : 0 < θ) (hθmax : θ ≤ 0.00000001) (hb : 0 < b)
    (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 200000 ≤ C ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] [MeasurableSpace G] [DiscreteMeasurableSpace G],
      ∀ (S : Finset G) (d L R e : ℝ) (q : ℕ → ℝ),
      (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
      1 ≤ d → C * d ^ (2 / α + 1 / (n : ℝ)) ≤ L → 1 ≤ R →
      1 ≤ e → e ≤ 2 * d → 0.99 * L ≤ Real.log R → Real.log R ≤ L →
      (S.card : ℝ) ≤ 10 * e * Real.log R →
      ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ e →
      (∃ g : G, g ∉ wordBall S ⌊R ^ (0.4 : ℝ)⌋₊) →
      (∀ j < n, ((wordBall S ⌊packingLadderRadius R j⌋₊).card : ℝ) ≤
        (packingLadderRadius R j) ^ q j) →
      (∀ r : ℝ, 1 < r → r ≤ R ^ (0.4 : ℝ) →
        b * (Real.log r) ^ α ≤ Real.log ((wordBall S ⌊r⌋₊).card : ℝ)) →
      ∃ i < n, ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) ≤ 20480 * e ∧
        let K₀ := (20480 * d) ^ (1 / (n : ℝ))
        let κ := multiscaleBudget θ K₀ (A * d) D
        0 < κ ∧ κ ≤ 0.001 ∧ dyadicAnnuli R e + 1 ≤ ⌊R⌋₊ ∧
        ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
          IsPolycyclic (N ⧸ derivedSeries N (originalMetricDepth R)) ∧
          ∃ T : Finset G,
            Subgroup.closure (T : Set G) =
              (derivedSeries N (originalMetricDepth R)).map N.subtype ∧
            (Subgroup.closure (T : Set G)).Normal ∧ (∀ t ∈ T, t⁻¹ ∈ T) ∧
            T ⊆ wordBall S ⌊R ^ κ⌋₊ ∧
            ((wordBall T ⌊R ^ (1 - κ)⌋₊).card : ℝ) ≤ R ^ e ∧
            ((wordBall T ⌊R ^ (packingRadiusExponent i * (1 - κ))⌋₊).card : ℝ) ≤
              (packingLadderRadius R i) ^ (q i - (D : ℝ) / (2432 * K₀)) ∧
            ∀ j < n, ((wordBall T ⌊R ^ (packingRadiusExponent j * (1 - κ))⌋₊).card : ℝ) ≤
              (packingLadderRadius R j) ^ q j := by
  obtain ⟨C, hC, hscale⟩ := exists_multiscale_induction_radius_scale hα hαmax hA hθ hθmax hb n hn
  refine ⟨C, hC, ?_⟩
  intro G _ _ _ _ S d L R e q hsym hgen hd hL hR he hemax hloglo hloghi
    hcard hvol hproper hinner hgrowth
  have hone : (1 : ℝ) ≤ 20480 * e := by linarith
  obtain ⟨_, _, hlog, hanalytic, _, _, _, _, _⟩ :=
    hscale d L R e 1 hd hL hR he hemax hloglo hloghi le_rfl hone
  obtain ⟨i, hi, D, hD, hDmax, hreduce⟩ := exists_regular_multiscale_reduction S hsym hgen hR
    (by linarith : 1 ≤ Real.log R) he hn q hcard hanalytic hvol hproper hinner
  have hDreal : (1 : ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨hκ, hκmax, _, _, hword, hgenRadius, hr, hrmax, hthreshold⟩ :=
    hscale d L R e D hd hL hR he hemax hloglo hloghi hDreal hDmax
  let K₀ := (20480 * d) ^ (1 / (n : ℝ))
  let κ := multiscaleBudget θ K₀ (A * d) D
  let r := R ^ (packingRadiusExponent n * κ / 100 / 100)
  have hlower := multiscale_lower_ball_of_log_growth S hthreshold (hgrowth r hr hrmax)
  obtain ⟨N, hnormalN, hneN, hpoly, T, hT, hnormalT, hsymT, hshortT, houter, hdrop, hother⟩ :=
    hreduce κ hκ hκmax hword hlower
  have hKi : 0 < (10240 * e) ^ (1 / (n : ℝ)) := by positivity
  have hK₀ : 0 < K₀ := by dsimp only [K₀]; positivity
  have hKle : (10240 * e) ^ (1 / (n : ℝ)) ≤ K₀ :=
    multiscale_running_window_le_reference (by linarith) hemax (by positivity)
  have hden : (D : ℝ) / (2432 * K₀) ≤ (D : ℝ) / (2432 * ((10240 * e) ^ (1 / (n : ℝ)))) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hKle (by norm_num))
  refine ⟨i, hi, D, hD, hDmax, hκ, hκmax, hgenRadius,
    N, hnormalN, hneN, hpoly, T, hT, hnormalT, hsymT, hshortT, houter, ?_, hother⟩
  apply hdrop.trans
  apply Real.rpow_le_rpow_of_exponent_le
    (Real.one_le_rpow hR (packingRadiusExponent_bounds i).1.le)
  linarith only [hden]

end Vtlean.Finitary
