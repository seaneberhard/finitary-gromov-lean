import Vtlean.Finitary.RegularSeedPacking
import Vtlean.Finitary.GeometricTopPackage

/-! # Function and operator package for actual regular-seed packing

The same space and projection have the packing, faithful function, rank,
retained-energy and leakage properties needed by the multiscale group step.
-/

namespace Vtlean.Finitary

open scoped lp

variable {G : Type*} [Group G] [DecidableEq G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

noncomputable local instance regularPackageRealInner : InnerProductSpace ℝ ℓ²(G, ℂ) :=
  InnerProductSpace.rclikeToReal ℂ ℓ²(G, ℂ)

noncomputable local instance regularPackageRealNormed : NormedSpace ℝ ℓ²(G, ℂ) :=
  (regularPackageRealInner (G := G)).toNormedSpace

noncomputable local instance regularPackageRealModule : Module ℝ ℓ²(G, ℂ) :=
  (regularPackageRealInner (G := G)).toNormedSpace.toModule

/-- Actual ball growth constructs one packing space, whose coefficient map is
faithful, with the retained-energy and leakage estimates for the same projection.
The generator and function estimates are uniform before any word-budget choice. -/
theorem exists_regular_packing_package (S : Finset G)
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
        (∀ (v : ℓ²(G, ℂ)) (x : G),
          |coefficientMap ρ k v x - ((S.erase 1).card : ℝ)⁻¹ *
            ∑ s ∈ S.erase 1, coefficientMap ρ k v (x * s)| ≤ ‖v‖ * R ^ (-0.39 : ℝ)) ∧
        ∃ i < n,
          let radius := packingLadderRadius R i
          let t := packingLadderTime R i
          let A := geometricWalkEnergy ρ (S.erase 1) hT k t
          ∃ cut ∈ Set.Icc (‖A‖ / 2) (3 * ‖A‖ / 4),
            (∀ μ ∈ spectrum ℝ A, ‖A‖ ^ 2 / 64 ≤ |cut - μ|) ∧
            ∃ V : Submodule ℝ ℓ²(G, ℂ), ∃ _ : FiniteDimensional ℝ V,
              GeometricTopPackage ρ (S.erase 1) hT k t cut V ∧
              (10240 * d)⁻¹ ≤ ‖A‖ ∧
              (Module.finrank ℝ V : ℝ) ≤ 2 * (10240 * d) ∧
              ∃ I : Finset V,
                I ⊆ projectedWordBallImage V ρ (S.erase 1) ⌊radius / 2⌋₊ k ∧
                I.Nonempty ∧ (∀ u ∈ I, ∀ v ∈ I, u ≠ v → 3 < ‖u - v‖) ∧
                radius ^ ((Module.finrank ℝ V : ℝ) / (2432 * K)) ≤ (I.card : ℝ) := by
  obtain ⟨hT, ε, hε, heps, φ, hk, i, hi, cut, hcut, hgap, V, hV, hVeq, _, hDub,
    I, hsub, hI, hsep, hcard⟩ :=
    exists_regular_seed_ladder_packing S hsym hgen hR hL hd hn hrub hscale hvol hproper
  let ρ := realRepresentation (rightRegular (𝕜 := ℂ) (G := G))
  let k := lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) (S.erase 1)) ε φ
  let : FiniteDimensional ℝ V := hV
  have hE : ((S.erase 1).card : ℝ)⁻¹ * ∑ s ∈ S.erase 1, ‖ρ s k - k‖ ^ 2 = 1 := hk.normalized
  have hrT : (1 : ℝ) ≤ (S.erase 1).card := by exact_mod_cast hT.card_pos
  have hrTle : ((S.erase 1).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_erase_le
  have hrTbound : ((S.erase 1).card : ℝ) ≤ 10 * d * Real.log R := hrTle.trans hrub
  have hC : (1 : ℝ) ≤ 10240 := by norm_num
  have hK : 1 ≤ (10240 * d) ^ (1 / (n : ℝ)) :=
    Real.one_le_rpow (by nlinarith : 1 ≤ 10240 * d) (by positivity)
  have hraw := packing_ladder_scale_of_log_radius hC hK
    (Real.log_nonneg (by nlinarith : 1 ≤ d * Real.log R)) n hscale
  have htime := packing_ladder_time_bounds hR hL hd hrT hC hK hrTbound hraw
  have hscaleT := packing_ladder_supplies_compression_scale hR hL hd hrT hC hrTbound n hscale
  have hlog : 40 ≤ Real.log R := by
    have hld := Real.log_nonneg hd
    have hlr := Real.log_nonneg hrT
    linarith
  have hgenT : Subgroup.closure (S.erase 1 : Set G) = ⊤ := by rw [closure_erase_one, hgen]
  obtain ⟨N, hNlo, hNhi, hgood⟩ := exists_good_generator_entropy_time (S.erase 1) hT
    (symmetric_erase_one S hsym) (Finset.notMem_erase 1 S) hgenT hR hlog (by linarith : 0 ≤ d)
    (by simpa only [wordBall_erase_one] using hvol)
  have hNpos : 0 < N := by
    have hp : (0 : ℝ) < N := (Real.rpow_pos_of_pos (by linarith : 0 < R) _).trans hNlo
    exact_mod_cast hp
  have hN : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  have hnorm := filtered_geometric_initial_norm_of_good_time (rightRegular (𝕜 := ℂ))
    (S.erase 1) hT (symmetric_erase_one S hsym) (Finset.notMem_erase 1 S) hgenT
    hε φ (hk.complex_energy hT) hR hd hscaleT heps (N - 1)
    (by simpa only [hN] using hNlo.le) (by simpa only [hN] using hNhi)
    (by simpa only [hN] using hgood)
  have hstart : (10240 * d)⁻¹ ≤ ‖geometricWalkEnergy ρ (S.erase 1) hT k (packingLadderTime R 0)‖ := by
    rw [packingLadderTime_zero (by linarith : 0 ≤ R)]
    exact hnorm
  have hnormi := geometricWalkEnergy_lower_in_time_ladder ρ (S.erase 1) hT k hstart
    (by linarith [(htime i hi.le).1]) (htime i hi.le).2
  have hpkg := geometricTopPackage_of_cutoff ρ (S.erase 1) hT k hE
    (htime i hi.le).1 hcut hgap V hVeq
  refine ⟨hT, ε, hε, heps, φ, hk, ?_, i, hi, cut, hcut, hgap, V, hV,
    hpkg, hnormi, hDub, I, hsub, hI, hsep, hcard⟩
  intro v x
  exact (coefficient_laplacian_bound ρ (S.erase 1) k v x).trans
    (mul_le_mul_of_nonneg_left (hk.laplacian_le_real_radius (by linarith : 0 < R) heps) (norm_nonneg v))

end Vtlean.Finitary
