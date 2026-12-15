import Vtlean.Finitary.MultiscaleGrowthTransport
import Vtlean.Finitary.MultiscaleInductionReduction
import Vtlean.Finitary.MetricGeneratorReduction

/-! # Generator reduction for every actual multiscale state -/

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]

/-- The literal Milnor radius budget supplies a small generating subset,
preserving all upper coordinates and every nonexhaustion witness. -/
theorem exists_reduced_multiscale_generators (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R e : ℝ} {q : ℕ → ℝ} {n : ℕ} (hR : 1 ≤ R) (he : 1 ≤ e)
    (hlog : 100000 ≤ Real.log R) (hm : dyadicAnnuli R e + 1 ≤ ⌊R⌋₊)
    (h : MultiscaleGrowthBounds S R e q n) :
    ∃ B : Finset G, B ⊆ S ∧ (∀ s ∈ B, s⁻¹ ∈ B) ∧
      Subgroup.closure (B : Set G) = ⊤ ∧ (B.card : ℝ) ≤ 10 * e * Real.log R ∧
      MultiscaleGrowthBounds B R e q n ∧
      ∀ r : ℕ, wordBall B r ⊆ wordBall S r := by
  have hstrict := volume_lt_two_pow_box_depth (by linarith : 0 < R) h.1
  obtain ⟨B, hBS, hsymB, hgenB, hcardB, _, hballs⟩ :=
    exists_metric_generating_subset_with_balls S hsym hgen hm hstrict
  have hcard : (B.card : ℝ) < 2 * ((dyadicAnnuli R e + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcardB
  have hmreal := original_metric_milnor_depth_le he hlog
  refine ⟨B, hBS, hsymB, hgenB, ?_, multiscale_growth_bounds_subset hBS h,
    fun r => (hballs r).1⟩
  have heL : 0 ≤ e * Real.log R := by positivity
  nlinarith

/-- One constant before the group gives a complete actual multiscale step
without a generator-count assumption. The lower-growth induction hypothesis
is only needed for symmetric generating subsets of the current set. -/
theorem exists_uniform_multiscale_reduced_step {α A θ b : ℝ}
    (hα : 1 ≤ α) (hαmax : α < 2) (hA : 1 ≤ A)
    (hθ : 0 < θ) (hθmax : θ ≤ 0.00000001) (hb : 0 < b)
    (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 200000 ≤ C ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] [MeasurableSpace G] [DiscreteMeasurableSpace G],
      ∀ (S : Finset G) (d L R e : ℝ) (q : ℕ → ℝ),
      (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
      1 ≤ d → C * d ^ (2 / α + 1 / (n : ℝ)) ≤ L → 1 ≤ R →
      1 ≤ e → e ≤ 2 * d → 0.99 * L ≤ Real.log R → Real.log R ≤ L →
      MultiscaleGrowthBounds S R e q n →
      (∃ g : G, g ∉ wordBall S ⌊R ^ (0.4 : ℝ)⌋₊) →
      (∀ U : Finset G, U ⊆ S → (∀ s ∈ U, s⁻¹ ∈ U) → Subgroup.closure (U : Set G) = ⊤ →
        ∀ r : ℝ, 1 < r → r ≤ R ^ (0.4 : ℝ) →
          b * (Real.log r) ^ α ≤ Real.log ((wordBall U ⌊r⌋₊).card : ℝ)) →
      ∃ i < n, ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) ≤ 20480 * e ∧
        let K₀ := (20480 * d) ^ (1 / (n : ℝ))
        let κ := multiscaleBudget θ K₀ (A * d) D
        0 < κ ∧ κ ≤ 0.001 ∧
        ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
          IsPolycyclic (N ⧸ derivedSeries N (originalMetricDepth R)) ∧
          ∃ T : Finset G,
            Subgroup.closure (T : Set G) =
              (derivedSeries N (originalMetricDepth R)).map N.subtype ∧
            (Subgroup.closure (T : Set G)).Normal ∧ (∀ t ∈ T, t⁻¹ ∈ T) ∧
            T ⊆ wordBall S ⌊R ^ κ⌋₊ ∧
            MultiscaleGrowthBounds T (R ^ (1 - κ)) (e / (1 - κ))
              (multiscaleUpdatedDegree q i ((D : ℝ) / (2432 * K₀)) κ) n := by
  obtain ⟨C₁, hC₁, hscale⟩ :=
    exists_multiscale_induction_radius_scale hα hαmax hA hθ hθmax hb n hn
  obtain ⟨C₂, hC₂, hreduce⟩ :=
    exists_uniform_multiscale_induction_reduction hα hαmax hA hθ hθmax hb n hn
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  intro G _ _ _ _ S d L R e q hsym hgen hd hL hR he hemax hloglo hloghi h hproper hgrowth
  have hpow : 0 ≤ d ^ (2 / α + 1 / (n : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hL₁ := (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hpow).trans hL
  have hL₂ := (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hpow).trans hL
  obtain ⟨_, _, hlog, _, _, hm, _, _, _⟩ :=
    hscale d L R e 1 hd hL₁ hR he hemax hloglo hloghi le_rfl (by linarith)
  obtain ⟨B, hBS, hsymB, hgenB, hcardB, hB, hballs⟩ :=
    exists_reduced_multiscale_generators S hsym hgen hR he hlog hm h
  have hproperB : ∃ g : G, g ∉ wordBall B ⌊R ^ (0.4 : ℝ)⌋₊ := by
    obtain ⟨g, hg⟩ := hproper
    exact ⟨g, fun hx => hg (hballs _ hx)⟩
  obtain ⟨i, hi, D, hD, hDmax, hκ, hκmax, _, N, hnormalN, hneN, hpoly,
    T, hT, hnormalT, hsymT, hshortT, houter, hdrop, hother⟩ :=
    hreduce B d L R e q hsymB hgenB hd hL₂ hR he hemax hloglo hloghi
      hcardB hB.1 hproperB hB.2 (hgrowth B hBS hsymB hgenB)
  exact ⟨i, hi, D, hD, hDmax, hκ, hκmax, N, hnormalN, hneN, hpoly,
    T, hT, hnormalT, hsymT, hshortT.trans (hballs _),
    multiscale_growth_bounds_step T (by linarith) (by linarith) houter hdrop hother⟩

end Vtlean.Finitary
