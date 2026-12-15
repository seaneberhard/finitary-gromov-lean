import Vtlean.Finitary.InductionLocality
import Vtlean.Finitary.MultiscaleGrowthTransport
import Vtlean.Finitary.WordDiameter

/-! # Original-metric locality and diameter in the multiscale recursion -/

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]

/-- Variable step budgets add in the original word metric, with literal floors.
The running radius `R^u` only needs `u≤1` for this cumulative estimate. -/
theorem multiscale_generator_locality_step {S T U : Finset G} {R u σ κ : ℝ}
    (hR : 1 ≤ R) (hu : u ≤ 1) (hκ : 0 ≤ κ)
    (hT : T ⊆ wordBall S ⌊R ^ σ⌋₊)
    (hU : U ⊆ wordBall T ⌊(R ^ u) ^ κ⌋₊) :
    U ⊆ wordBall S ⌊R ^ (σ + κ)⌋₊ := by
  have hRp : 0 < R := by linarith
  rw [← Real.rpow_mul hRp.le] at hU
  have hrad : u * κ ≤ κ := by nlinarith
  have hshort := hU.trans (wordBall_mono T (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hR hrad)))
  exact hshort.trans (wordBall_rpow_change_generators hRp hT)

/-- The entire analytic ball stays inside the original half-power ball whenever
the cumulative budget is at most `0.01`. -/
theorem multiscale_analytic_ball_subset {S T : Finset G} {R u σ : ℝ}
    (hR : 1 ≤ R) (hu : u ≤ 1) (hσ : σ ≤ 0.01)
    (hT : T ⊆ wordBall S ⌊R ^ σ⌋₊) :
    wordBall T ⌊(R ^ u) ^ (0.4 : ℝ)⌋₊ ⊆ wordBall S ⌊R ^ (0.5 : ℝ)⌋₊ := by
  have hRp : 0 < R := by linarith
  rw [← Real.rpow_mul hRp.le]
  apply (wordBall_rpow_change_generators hRp hT).trans
  apply wordBall_mono S (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hR ?_))
  linarith

variable [Finite G]

/-- A nonexhausted floored real ball has real radius strictly below the actual
integer diameter. This also treats radii between consecutive integers. -/
theorem radius_lt_diameter_of_nonexhaustion (T : Finset G)
    (hsym : ∀ t ∈ T, t⁻¹ ∈ T) (hgen : Subgroup.closure (T : Set G) = ⊤)
    {r : ℝ} (hproper : ∃ g : G, g ∉ wordBall T ⌊r⌋₊) :
    r < wordDiameter T hsym hgen := by
  have hn : ⌊r⌋₊ < wordDiameter T hsym hgen := by
    by_contra h
    have hfull := (wordDiameter_le_iff T hsym hgen ⌊r⌋₊).mp (le_of_not_gt h)
    obtain ⟨g, hg⟩ := hproper
    exact hg (hfull g)
  have hc : (⌊r⌋₊ : ℝ) + 1 ≤ wordDiameter T hsym hgen := by exact_mod_cast hn
  exact (Nat.lt_floor_add_one r).trans_le hc

/-- In a fixed finite running group, exhaustion at the analytic radius would
contradict the original diameter. No simple-group assumption is needed here. -/
theorem multiscale_nonexhaustion_of_original_diameter (S T : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R u σ : ℝ} (hR : 1 < R) (hdiam : R ≤ wordDiameter S hsym hgen)
    (hu : u ≤ 1) (hσ : σ ≤ 0.01) (hT : T ⊆ wordBall S ⌊R ^ σ⌋₊) :
    ∃ g : G, g ∉ wordBall T ⌊(R ^ u) ^ (0.4 : ℝ)⌋₊ := by
  by_contra h
  push Not at h
  have hfull : ∀ g : G, g ∈ wordBall S ⌊R ^ (0.5 : ℝ)⌋₊ :=
    fun g => multiscale_analytic_ball_subset hR.le hu hσ hT (h g)
  have hdiam' := (wordDiameter_le_iff S hsym hgen _).mpr hfull
  have hdiamreal : (wordDiameter S hsym hgen : ℝ) ≤ R ^ (0.5 : ℝ) := by
    exact (show (wordDiameter S hsym hgen : ℝ) ≤ (⌊R ^ (0.5 : ℝ)⌋₊ : ℝ) by
      exact_mod_cast hdiam').trans (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
  have hsmall : R ^ (0.5 : ℝ) < R := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hR
      (by norm_num : (0.5 : ℝ) < 1)
  linarith

/-- Every generating subset used by metric reduction has the same available
lower-growth hypothesis up to the analytic radius. The radius is proved below
that subset's own diameter, rather than assumed to be so. -/
theorem multiscale_growth_hypothesis_of_diameter (S T : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R u σ b α : ℝ} (hR : 1 < R) (hdiam : R ≤ wordDiameter S hsym hgen)
    (hu : u ≤ 1) (hσ : σ ≤ 0.01) (hT : T ⊆ wordBall S ⌊R ^ σ⌋₊)
    (hgrowth : ∀ (U : Finset G) (hsymU : ∀ s ∈ U, s⁻¹ ∈ U)
      (hgenU : Subgroup.closure (U : Set G) = ⊤), ∀ r : ℝ, 1 < r →
        r ≤ wordDiameter U hsymU hgenU →
        b * (Real.log r) ^ α ≤ Real.log ((wordBall U ⌊r⌋₊).card : ℝ)) :
    ∀ U : Finset G, U ⊆ T → (∀ s ∈ U, s⁻¹ ∈ U) →
      Subgroup.closure (U : Set G) = ⊤ →
      ∀ r : ℝ, 1 < r → r ≤ (R ^ u) ^ (0.4 : ℝ) →
        b * (Real.log r) ^ α ≤ Real.log ((wordBall U ⌊r⌋₊).card : ℝ) := by
  intro U hUT hsymU hgenU r hr hrmax
  have hproper := multiscale_nonexhaustion_of_original_diameter S U hsym hgen hR hdiam
    hu hσ (hUT.trans hT)
  have hdiamU := radius_lt_diameter_of_nonexhaustion U hsymU hgenU hproper
  exact hgrowth U hsymU hgenU r hr (hrmax.trans hdiamU.le)

end Vtlean.Finitary
