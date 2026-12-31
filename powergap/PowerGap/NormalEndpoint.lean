/- The normal-section and inverse theorems at the common endpoint.
   Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NormalRadii
public import PowerGap.BeyondFour

@[expose] public noncomputable section
namespace Growth.NormalEndpoint
open BGT.Gap.Power BGT.Gap.Power.Ratio
open NormalScale NormalTails NormalResults Real
universe v

/-- A common constant works for all the order parameters, alphabets,
radii and exponents in the indicated interval. -/
theorem interval :
    ∃ d : ℝ, 0 < d ∧ d < 1/4 ∧
      ∀ α : ℝ, 0 < α → α ≤ 40000001/10000000 → Early α d := by
  obtain ⟨_,c,_,cp,f⟩ := Growth.BeyondFour.interval.{0}
  obtain ⟨d,dp,dl,h⟩ := NormalScale.early (by norm_num : (0:ℝ) < 40000001/10000000) cp
  exact ⟨d,dp,dl,fun α p u => h p u (f α p u).relative.toRelativeCertificate⟩

/-- A single short word whose order is large in the abelianization
of its normal closure. The whole derived subgroup is short as well. -/
theorem witness :
    ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ 40000001/10000000 →
      ∀ {G : Type v} [Group G] {m : ℕ}, 0 < m →
        ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
        ∀ {r R : ℝ}, 1 ≤ r → 2*r < R → Reaches A R →
          between A r R ≤ d*(height (R/r/m))^α →
          r*(m*√(R/r/m)) < R ∧ Found A (r*√(R/r/m)) (r*(m*√(R/r/m))) m := by
  obtain ⟨d,dp,_,f⟩ := interval
  refine ⟨d,dp,?_⟩
  intro α p u G _ m pos A top r R lo hi far cap
  exact NormalScale.point (f α p u) pos A top lo hi far cap

/-- Choose the order threshold from the observed volume ratio. -/
theorem inverse :
    ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ 40000001/10000000 →
      ∀ {G : Type v} [Group G] (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
        ∀ {r R z : ℝ}, 1 ≤ r → 2*r < R → Reaches A R → 1 ≤ z → z ≤ R/r →
          between A r R ≤ d*(log z)^α → Found A (r*√(2*z)) (R/√z) ⌊R/r/z⌋₊ := by
  obtain ⟨d,dp,_,f⟩ := interval
  refine ⟨d,dp,?_⟩
  intro α p u G _ A top r R z lo hi far a b cap
  exact NormalInverse.refineAt (f α p u) dp p A top lo hi far a b cap

/-- Absolute and relative estimates test normal subgroups only when
their derived subgroup is contained in the outer ball. -/
theorem growth :
    ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ 40000001/10000000 →
      ∀ {G : Type v} [Group G] [Finite G] {m : ℕ}, 0 < m →
        ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
        ∀ {R : ℝ}, 1 ≤ R → R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
          NormalResults.Local (ball A R) m →
            d*(height (R/m))^α < log ((ball A R).card:ℝ) ∧
            ∀ {r : ℝ}, 1 ≤ r → 2*r < R → d*(height (R/r/m))^α < between A r R := by
  obtain ⟨d,dp,dl,f⟩ := interval
  refine ⟨d,dp,?_⟩
  intro α p u G _ _ m pos A top R lo hi b
  refine ⟨localAbsolute (f α p u) dl pos A top b lo hi,?_⟩
  intro r hr hR
  exact localRelative (f α p u) pos A top hr hR (reaches A hi) b

/-- Linear dependence on the maximum exponent of normal
abelianizations, with the original generating set in the denominator. -/
theorem relative_diameter :
    ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ 40000001/10000000 →
      ∀ {G : Type v} [Group G] [Finite G] {m : ℕ}, 0 < m → NormalResults.Bound G m →
        ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
          2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
          ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
            m*exp ((log ((Nat.card G:ℝ)/A.card)/d)^(1/α)) := by
  obtain ⟨d,dp,_,f⟩ := interval
  refine ⟨d,dp,?_⟩
  intro α p u G _ _ m pos b A top big
  exact diameter_generators (f α p u) dp p pos b A top big

end Growth.NormalEndpoint
end
