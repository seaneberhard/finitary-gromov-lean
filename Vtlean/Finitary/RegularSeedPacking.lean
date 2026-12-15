import Vtlean.Finitary.GoodTimeGeometricNorm
import Vtlean.Finitary.PackingNormScale
import Vtlean.Finitary.ManuscriptPackingLadder
import Vtlean.Finitary.SeedScale

/-! # Actual rank-dependent packing from polynomial word-ball growth

The regular seed, good entropy time, initial geometric norm, covariance window,
spectral top space and separated projected word-ball subset are all constructed.
-/

namespace Vtlean.Finitary

open scoped lp

variable {G : Type*} [Group G] [DecidableEq G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

noncomputable local instance regularPackingRealInner : InnerProductSpace ℝ ℓ²(G, ℂ) :=
  InnerProductSpace.rclikeToReal ℂ ℓ²(G, ℂ)

-- Keep the real submodules on the same scalar-restricted Hilbert structure.
noncomputable local instance regularPackingRealNormed : NormedSpace ℝ ℓ²(G, ℂ) :=
  (regularPackingRealInner (G := G)).toNormedSpace

noncomputable local instance regularPackingRealModule : Module ℝ ℓ²(G, ℂ) :=
  (regularPackingRealInner (G := G)).toNormedSpace.toModule

/-- A single original volume bound, nonexhaustion of the seed ball, generator
count bound and manuscript scale threshold construct genuine rank-dependent
packing in an actual geometric spectral top space. The initial norm and good
covariance window are conclusions of the proof, not additional inputs. -/
theorem exists_regular_seed_ladder_packing (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R d : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ Real.log R) (hd : 1 ≤ d)
    {n : ℕ} (hn : 0 < n) (hrub : (S.card : ℝ) ≤ 10 * d * Real.log R)
    (hscale : packingLadderScaleConstant 10240 n * ((10240 * d) ^ (1 / (n : ℝ)) +
      Real.log (d * Real.log R) + 1) ≤ Real.log R)
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d)
    (hproper : ∃ g : G, g ∉ wordBall S ⌊R ^ (0.4 : ℝ)⌋₊) :
    ∃ hT : (S.erase 1).Nonempty, ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ^ (-0.78 : ℝ) ∧
      ∃ φ : ℓ²(G, ℂ),
        let ρ := realRepresentation (rightRegular (𝕜 := ℂ) (G := G))
        let k := lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) (S.erase 1)) ε φ
        let K := (10240 * d) ^ (1 / (n : ℝ))
        RegularSeedProperties (S.erase 1) ε k ∧
        ∃ i < n,
          let radius := packingLadderRadius R i
          let A := geometricWalkEnergy ρ (S.erase 1) hT k (packingLadderTime R i)
          ∃ cut ∈ Set.Icc (‖A‖ / 2) (3 * ‖A‖ / 4),
            (∀ μ ∈ spectrum ℝ A, ‖A‖ ^ 2 / 64 ≤ |cut - μ|) ∧
            ∃ V : Submodule ℝ ℓ²(G, ℂ), ∃ _ : FiniteDimensional ℝ V,
              V = compactHighSpace A cut ∧ (1 : ℕ) ≤ Module.finrank ℝ V ∧
              (Module.finrank ℝ V : ℝ) ≤ 2 * (10240 * d) ∧
              ∃ I : Finset V,
                I ⊆ projectedWordBallImage V ρ (S.erase 1) ⌊radius / 2⌋₊ k ∧
                I.Nonempty ∧ (∀ u ∈ I, ∀ v ∈ I, u ≠ v → 3 < ‖u - v‖) ∧
                radius ^ ((Module.finrank ℝ V : ℝ) / (2432 * K)) ≤ (I.card : ℝ) := by
  have hT0 := erase_one_nonempty_of_proper_ball S hsym hgen ⌊R ^ (0.4 : ℝ)⌋₊ hproper
  have hrT : (1 : ℝ) ≤ (S.erase 1).card := by exact_mod_cast hT0.card_pos
  have hrTle : ((S.erase 1).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_erase_le
  have hrTbound : ((S.erase 1).card : ℝ) ≤ 10 * d * Real.log R := hrTle.trans hrub
  have hscaleT := packing_ladder_supplies_compression_scale hR hL hd hrT
    (by norm_num : (1 : ℝ) ≤ 10240) hrTbound n hscale
  have hseedScale : 100000000 * (Real.log d + 1) ≤ Real.log R := by
    have := Real.log_nonneg hrT
    linarith
  obtain ⟨hT, N, hNlo, hNhi, hgood, ε, hε, heps, φ, hk⟩ :=
    exists_manuscript_seed_and_entropy_time_of_log S hsym hgen hR hd hseedScale hvol hproper
  have hNpos : 0 < N := by
    have hp : (0 : ℝ) < N := (Real.rpow_pos_of_pos (by linarith : 0 < R) _).trans hNlo
    exact_mod_cast hp
  have hN : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  have hgenT : Subgroup.closure (S.erase 1 : Set G) = ⊤ := by rw [closure_erase_one, hgen]
  have hnorm := filtered_geometric_initial_norm_of_good_time (rightRegular (𝕜 := ℂ))
    (S.erase 1) hT (symmetric_erase_one S hsym) (Finset.notMem_erase 1 S) hgenT
    hε φ (hk.complex_energy hT) hR hd hscaleT heps (N - 1)
    (by simpa only [hN] using hNlo.le) (by simpa only [hN] using hNhi)
    (by simpa only [hN] using hgood)
  refine ⟨hT, ε, hε, heps, φ, hk, ?_⟩
  exact exists_manuscript_ladder_packing (rightRegular (𝕜 := ℂ)) (S.erase 1) hT
    (symmetric_erase_one S hsym) hε φ (hk.complex_energy hT) hR hL hd
    (by norm_num : (1 : ℝ) ≤ 10240) hn hrTbound hscale heps hnorm

end Vtlean.Finitary
