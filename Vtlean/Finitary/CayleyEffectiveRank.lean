import Vtlean.Finitary.FilteredEffectiveRank
import Vtlean.Finitary.CayleySeed

/-!
# Effective rank for the regular seed at a good Cayley entropy time

The entropy smallness follows from the good-time bound and an explicit scale
separation. The regular seed supplies the complex filter normalization.
-/

namespace Vtlean.Finitary

open scoped lp InnerProductSpace

variable {G : Type*} [Group G] [DecidableEq G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

noncomputable local instance cayleyRankRealInner : InnerProductSpace ℝ ℓ²(G, ℂ) :=
  InnerProductSpace.rclikeToReal ℂ ℓ²(G, ℂ)

omit [Group G] [DecidableEq G] [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- A good time is a small directional-entropy time under the explicit separation. -/
theorem entropy_small_of_good_time (r n : ℕ) {d h : ℝ} (hn : 0 < n)
    (hgood : (n : ℝ) * h ≤ 40 * d) (hsep : 80 * (r : ℝ) * d ≤ n) :
    (r : ℝ) * h ≤ 1 / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left hgood (Nat.cast_nonneg r)
  nlinarith

omit [DecidableEq G] [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- Normalized regular energy is exactly the normalization used by the filter API. -/
theorem RegularSeedProperties.complex_energy {S : Finset G} (hS : S.Nonempty)
    {ε : ℝ} {k : ℓ²(G, ℂ)} (hk : RegularSeedProperties S ε k) :
    2 * (⟪representationLaplacian (rightRegular (𝕜 := ℂ)) S k, k⟫_ℂ).re = 1 := by
  have h := hk.normalized
  change (S.card : ℝ)⁻¹ * ∑ s ∈ S,
    ‖realRepresentation (rightRegular (𝕜 := ℂ)) s k - k‖ ^ 2 = 1 at h
  rw [seed_energy_identity _ _ hS, ← representationLaplacian_apply, real_inner_eq_re_inner ℂ] at h
  exact h

/-- The actual filtered regular seed has effective rank at most `560d`.
Only the explicit good-time and scale-separation inputs remain in this wrapper. -/
theorem regularSeed_effectiveRank_of_good_time (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {ε d : ℝ} (hε : 0 < ε) (hd : 1 ≤ d)
    (φ : ℓ²(G, ℂ))
    (hk : RegularSeedProperties S ε
      (lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) S) ε φ))
    (N : ℕ) (hN : 0 < N)
    (hgood : (N : ℝ) * (generatorEntropy S hS N - generatorEntropy S hS (N - 1)) ≤ 40 * d)
    (hsep : 80 * (S.card : ℝ) * d ≤ N) :
    let ρ := realRepresentation (rightRegular (G := G) (𝕜 := ℂ))
    let k := lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) S) ε φ
    let θ := effectiveRankShift ρ S hS k (N - 1) ε
    0 < θ ∧
      θ ≤ Real.sqrt (2 * S.card / (N : ℝ)) + 2 * (N : ℝ) * ε + 4 * (N : ℝ) ^ 2 * ε ^ 2 ∧
      finiteRankTrace (positiveResolvent (averagedWalkEnergy ρ S hS k N) θ *
        walkEnergyAt ρ S hS k 1) ≤ 560 * d := by
  have hidx : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hsmall := entropy_small_of_good_time S.card N hN hgood hsep
  have h := filtered_effectiveRank (rightRegular (𝕜 := ℂ)) S hS hsym h1 hgen hε φ
    (hk.complex_energy hS) (N - 1) (by simpa only [hidx] using hsmall)
  dsimp only at h ⊢
  rw [hidx] at h
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  have hm : max ((N : ℝ) * (generatorEntropy S hS N - generatorEntropy S hS (N - 1))) 1 ≤
      40 * d := max_le hgood (by linarith)
  nlinarith

end Vtlean.Finitary
