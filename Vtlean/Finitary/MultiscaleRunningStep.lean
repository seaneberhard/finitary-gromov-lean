import Vtlean.Finitary.MultiscaleGeneratorReduction
import Vtlean.Finitary.MultiscaleJNVPContinuation
import Vtlean.Finitary.MultiscaleDiameterLocality

/-! # Actual running-group steps in the two manuscript branches -/

namespace Vtlean.Finitary

/-- For JNVP running groups the actual uniform reduction continues into an
actual JNVP quotient, with all updated coordinates and future nonexhaustion. -/
theorem exists_uniform_JNVP_multiscale_step {α A θ b : ℝ}
    (hα : 1 ≤ α) (hαmax : α < 2) (hA : 1 ≤ A)
    (hθ : 0 < θ) (hθmax : θ ≤ 0.00000001) (hb : 0 < b)
    (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 200000 ≤ C ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] [MeasurableSpace G] [DiscreteMeasurableSpace G],
      ∀ (S : Finset G) (d L R e : ℝ) (q : ℕ → ℝ),
      IsJustNonVirtuallyPolycyclic G →
      (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
      1 ≤ d → C * d ^ (2 / α + 1 / (n : ℝ)) ≤ L → 1 ≤ R →
      1 ≤ e → e ≤ 2 * d → 0.99 * L ≤ Real.log R → Real.log R ≤ L →
      MultiscaleGrowthBounds S R e q n →
      (∀ U : Finset G, (∀ s ∈ U, s⁻¹ ∈ U) → Subgroup.closure (U : Set G) = ⊤ →
        ∀ r : ℝ, 1 < r → b * (Real.log r) ^ α ≤ Real.log ((wordBall U ⌊r⌋₊).card : ℝ)) →
      ∃ i < n, ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) ≤ 20480 * e ∧
        let K₀ := (20480 * d) ^ (1 / (n : ℝ))
        let κ := multiscaleBudget θ K₀ (A * d) D
        0 < κ ∧ κ ≤ 0.001 ∧
        ∃ (K : Subgroup G) (T : Finset G), K.Normal ∧
          Subgroup.closure (T : Set G) = K ∧ T ⊆ wordBall S ⌊R ^ κ⌋₊ ∧
          ∃ (M : Subgroup K) (hM : M.Normal),
            let _ := hM
            let _ := Classical.decEq (K ⧸ M)
            ∃ V : Finset (K ⧸ M), IsJustNonVirtuallyPolycyclic (K ⧸ M) ∧
              (∀ v ∈ V, v⁻¹ ∈ V) ∧ Subgroup.closure (V : Set (K ⧸ M)) = ⊤ ∧
              MultiscaleGrowthBounds V (R ^ (1 - κ)) (e / (1 - κ))
                (multiscaleUpdatedDegree q i ((D : ℝ) / (2432 * K₀)) κ) n ∧
              ∀ r : ℝ, ∃ g : K ⧸ M, g ∉ wordBall V ⌊r⌋₊ := by
  obtain ⟨C, hC, hstep⟩ :=
    exists_uniform_multiscale_reduced_step hα hαmax hA hθ hθmax hb n hn
  refine ⟨C, hC, ?_⟩
  intro G _ _ _ _ S d L R e q hG hsym hgen hd hL hR he hemax hloglo hloghi h hgrowth
  obtain ⟨i, hi, D, hD, hDmax, hκ, hκmax, N, hnormalN, hneN, hpoly,
    T, hT, hnormalT, hsymT, hshortT, hnew⟩ :=
    hstep S d L R e q hsym hgen hd hL hR he hemax hloglo hloghi h
      (hG.wordBall_nonexhaustion S _) (fun U _ hs hg r hr _ => hgrowth U hs hg r hr)
  let K := Subgroup.closure (T : Set G)
  let := hnormalN
  let : K.Normal := hnormalT
  have hKN : K ≤ N := by
    rw [show K = (derivedSeries N (originalMetricDepth R)).map N.subtype from hT]
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have heq : K.subgroupOf N = derivedSeries N (originalMetricDepth R) := by
    rw [show K = (derivedSeries N (originalMetricDepth R)).map N.subtype from hT]
    exact mapped_derived_subgroupOf_eq G N _
  have hpolyK : IsPolycyclic (N ⧸ K.subgroupOf N) :=
    IsPolycyclic.of_injective (QuotientGroup.quotientMulEquivOfEq heq).toMonoidHom
      (QuotientGroup.quotientMulEquivOfEq heq).injective hpoly
  obtain ⟨M, hM, _, _, V, _, _, _, hJNVP, hsymV, hgenV, hV, _, hproperV⟩ :=
    exists_JNVP_multiscale_continuation hG N K hneN hKN hpolyK T rfl hsymT hnew
  exact ⟨i, hi, D, hD, hDmax, hκ, hκmax, K, T, hnormalT, rfl, hshortT,
    M, hM, V, hJNVP, hsymV, hgenV, hV, hproperV⟩

/-- In a finite nonabelian simple group the actual new set generates the same
group. The lower-growth hypothesis is only used below each reduced set's own
diameter, which is proved from the current nonexhaustion witness. -/
theorem exists_uniform_simple_multiscale_step {α A θ b : ℝ}
    (hα : 1 ≤ α) (hαmax : α < 2) (hA : 1 ≤ A)
    (hθ : 0 < θ) (hθmax : θ ≤ 0.00000001) (hb : 0 < b)
    (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 200000 ≤ C ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] [MeasurableSpace G]
        [DiscreteMeasurableSpace G] [Finite G] [IsSimpleGroup G],
      ∀ (S : Finset G) (d L R e : ℝ) (q : ℕ → ℝ),
      (¬ ∀ x y : G, x * y = y * x) →
      (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
      1 ≤ d → C * d ^ (2 / α + 1 / (n : ℝ)) ≤ L → 1 ≤ R →
      1 ≤ e → e ≤ 2 * d → 0.99 * L ≤ Real.log R → Real.log R ≤ L →
      MultiscaleGrowthBounds S R e q n →
      (∃ g : G, g ∉ wordBall S ⌊R ^ (0.4 : ℝ)⌋₊) →
      (∀ (U : Finset G) (hsymU : ∀ s ∈ U, s⁻¹ ∈ U)
        (hgenU : Subgroup.closure (U : Set G) = ⊤), ∀ r : ℝ, 1 < r →
          r ≤ wordDiameter U hsymU hgenU →
          b * (Real.log r) ^ α ≤ Real.log ((wordBall U ⌊r⌋₊).card : ℝ)) →
      ∃ i < n, ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) ≤ 20480 * e ∧
        let K₀ := (20480 * d) ^ (1 / (n : ℝ))
        let κ := multiscaleBudget θ K₀ (A * d) D
        0 < κ ∧ κ ≤ 0.001 ∧
        ∃ T : Finset G, (∀ t ∈ T, t⁻¹ ∈ T) ∧ Subgroup.closure (T : Set G) = ⊤ ∧
          T ⊆ wordBall S ⌊R ^ κ⌋₊ ∧
          MultiscaleGrowthBounds T (R ^ (1 - κ)) (e / (1 - κ))
            (multiscaleUpdatedDegree q i ((D : ℝ) / (2432 * K₀)) κ) n := by
  obtain ⟨C, hC, hstep⟩ :=
    exists_uniform_multiscale_reduced_step hα hαmax hA hθ hθmax hb n hn
  refine ⟨C, hC, ?_⟩
  intro G _ _ _ _ _ _ S d L R e q hnonab hsym hgen hd hL hR he hemax hloglo hloghi
    h hproper hgrowth
  have hlower : ∀ U : Finset G, U ⊆ S → (∀ s ∈ U, s⁻¹ ∈ U) →
      Subgroup.closure (U : Set G) = ⊤ → ∀ r : ℝ, 1 < r → r ≤ R ^ (0.4 : ℝ) →
        b * (Real.log r) ^ α ≤ Real.log ((wordBall U ⌊r⌋₊).card : ℝ) := by
    intro U hUS hsymU hgenU r hr hrmax
    have hproperU : ∃ g : G, g ∉ wordBall U ⌊R ^ (0.4 : ℝ)⌋₊ := by
      obtain ⟨g, hg⟩ := hproper
      exact ⟨g, fun hx => hg (wordBall_subset_of_generators_subset hUS _ hx)⟩
    exact hgrowth U hsymU hgenU r hr
      (hrmax.trans (radius_lt_diameter_of_nonexhaustion U hsymU hgenU hproperU).le)
  obtain ⟨i, hi, D, hD, hDmax, hκ, hκmax, N, hnormalN, hneN, _,
    T, hT, _, hsymT, hshortT, hnew⟩ :=
    hstep S d L R e q hsym hgen hd hL hR he hemax hloglo hloghi h hproper hlower
  have htop := (normal_and_derived_eq_top_of_nonabelian_simple N hnormalN hneN hnonab).2
  exact ⟨i, hi, D, hD, hDmax, hκ, hκmax, T, hsymT, hT.trans (htop _), hshortT, hnew⟩

end Vtlean.Finitary
