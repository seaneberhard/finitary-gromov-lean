import Vtlean.Finitary.RegularPackingPackage
import Vtlean.Finitary.MultiscaleCollisionPacking

/-! # Rank-dependent multiscale group reduction from the original word-ball hypotheses -/

namespace Vtlean.Finitary

open scoped lp

variable {G : Type*} [Group G] [DecidableEq G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

noncomputable local instance multiscaleRegularRealInner : InnerProductSpace ℝ ℓ²(G, ℂ) :=
  InnerProductSpace.rclikeToReal ℂ ℓ²(G, ℂ)

noncomputable local instance multiscaleRegularRealNormed : NormedSpace ℝ ℓ²(G, ℂ) :=
  (multiscaleRegularRealInner (G := G)).toNormedSpace

noncomputable local instance multiscaleRegularRealModule : Module ℝ ℓ²(G, ℂ) :=
  (multiscaleRegularRealInner (G := G)).toNormedSpace.toModule

/-- Original ball growth constructs the actual regular packing and fixes its
radius index and positive rank before the word parameter. Every subsequent
admissible word budget and lower-ball condition construct the genuine normal
subgroups and all the multiscale volume bounds, with the selected rank drop. -/
theorem exists_regular_multiscale_reduction (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R d : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ Real.log R) (hd : 1 ≤ d)
    {n : ℕ} (hn : 0 < n) (e : ℕ → ℝ) (hrub : (S.card : ℝ) ≤ 10 * d * Real.log R)
    (hscale : packingLadderScaleConstant 10240 n * ((10240 * d) ^ (1 / (n : ℝ)) +
      Real.log (d * Real.log R) + 1) ≤ Real.log R)
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d)
    (hproper : ∃ g : G, g ∉ wordBall S ⌊R ^ (0.4 : ℝ)⌋₊)
    (hinner : ∀ j < n, ((wordBall S ⌊packingLadderRadius R j⌋₊).card : ℝ) ≤
      (packingLadderRadius R j) ^ e j) :
    ∃ i < n, ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) ≤ 20480 * d ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ 0.001 →
        (2000000 / packingRadiusExponent n) * Real.log (d * Real.log R) ^ 2 ≤ κ * Real.log R →
        Real.exp (2001 * (D : ℝ) ^ 2) ≤
          ((wordBall S ⌊R ^ (packingRadiusExponent n * κ / 100 / 100)⌋₊).card : ℝ) →
        ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
          IsPolycyclic (N ⧸ derivedSeries N (originalMetricDepth R)) ∧
          ∃ T : Finset G,
            Subgroup.closure (T : Set G) =
              (derivedSeries N (originalMetricDepth R)).map N.subtype ∧
            (Subgroup.closure (T : Set G)).Normal ∧ (∀ t ∈ T, t⁻¹ ∈ T) ∧
            T ⊆ wordBall S ⌊R ^ κ⌋₊ ∧
            ((wordBall T ⌊R ^ (1 - κ)⌋₊).card : ℝ) ≤ R ^ d ∧
            ((wordBall T ⌊R ^ (packingRadiusExponent i * (1 - κ))⌋₊).card : ℝ) ≤
              (packingLadderRadius R i) ^ (e i - (D : ℝ) / (2432 * ((10240 * d) ^ (1 / (n : ℝ))))) ∧
            ∀ j < n, ((wordBall T ⌊R ^ (packingRadiusExponent j * (1 - κ))⌋₊).card : ℝ) ≤
              (packingLadderRadius R j) ^ e j := by
  classical
  obtain ⟨hS₀, ε, hε, heps, φ, _, _, i, hi, cut, _, _, V, hV, hpkg, hnorm, hDmax,
    I, hsub, _, hsep, hsize⟩ :=
    exists_regular_packing_package S hsym hgen hR hL hd hn hrub hscale hvol hproper
  let ρ := realRepresentation (rightRegular (𝕜 := ℂ) (G := G))
  let k := lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) (S.erase 1)) ε φ
  let K := (10240 * d) ^ (1 / (n : ℝ))
  let : FiniteDimensional ℝ V := hV
  have hK : 1 ≤ K := Real.one_le_rpow (by nlinarith : 1 ≤ 10240 * d) (by positivity)
  have hH : 0 ≤ Real.log (d * Real.log R) := Real.log_nonneg (by nlinarith)
  have hraw := packing_ladder_scale_of_log_radius (by norm_num : (1 : ℝ) ≤ 10240) hK hH n hscale
  have ha₀ub := (packingRadiusExponent_bounds n).2
  have hLbig : 100000 ≤ Real.log R := by
    have haL := mul_le_mul_of_nonneg_right ha₀ub (show 0 ≤ Real.log R by linarith)
    nlinarith only [hraw, haL, hH, hK]
  have hscalei := packing_ladder_scale_uniform hR hi.le hraw
  have hcard₀ : ((S.erase 1).card : ℝ) ≤ 10 * d * Real.log R :=
    (show ((S.erase 1).card : ℝ) ≤ S.card by exact_mod_cast Finset.card_erase_le).trans hrub
  have hgen₀ : Subgroup.closure (S.erase 1 : Set G) = ⊤ := by rw [closure_erase_one, hgen]
  refine ⟨i, hi, Module.finrank ℝ V, hpkg.rank_pos, ?_, ?_⟩
  · nlinarith only [hDmax]
  · intro κ hκ hκmax hword hlower
    obtain ⟨A, hnormalA, hnontrivialA, hpoly, T, hT, hnormalT, hsymT, _, hshortT,
      houter, hdrop, hother⟩ := exists_multiscale_collision_packing_subgroup ρ (S.erase 1) hS₀ k V I
        (symmetric_erase_one S hsym) hgen₀ hpkg hR hLbig hd
        (by norm_num : (1 : ℝ) ≤ 10240) hK (packingRadiusExponent_bounds n).1
        (packingRadiusExponent_antitone hi.le) (packingRadiusExponent_bounds i).2 hκ hκmax
        hcard₀ hscalei hword hnorm (by simpa only [wordBall_erase_one] using hvol)
        (by simpa only [wordBall_erase_one] using hlower) hsub
        (fun u hu v hv hne => (hsep u hu v hv hne).le) hsize
        (by simpa only [wordBall_erase_one, packingLadderRadius] using hinner i hi)
    refine ⟨Subgroup.closure (A : Set G), hnormalA, hnontrivialA, hpoly,
      T, hT, hnormalT, hsymT, ?_, houter, hdrop, ?_⟩
    · simpa only [wordBall_erase_one] using hshortT
    · intro j hj
      exact hother (packingRadiusExponent j) (e j) (packingRadiusExponent_antitone hj.le)
        (by simpa only [wordBall_erase_one, packingLadderRadius] using hinner j hj)

omit [DecidableEq G] [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- In a nonabelian simple group, both the constructed nontrivial normal
subgroup and every one of its mapped derived levels are the whole group. -/
theorem normal_and_derived_eq_top_of_nonabelian_simple [IsSimpleGroup G]
    (N : Subgroup G) (hnormal : N.Normal) (hne : N ≠ ⊥)
    (hnonab : ¬ ∀ x y : G, x * y = y * x) :
    N = ⊤ ∧ ∀ i, (derivedSeries N i).map N.subtype = ⊤ := by
  have hN : N = ⊤ := hnormal.eq_bot_or_eq_top.resolve_left hne
  have hsurj : Function.Surjective N.subtype := by
    intro x
    refine ⟨⟨x, ?_⟩, rfl⟩
    rw [hN]; exact Subgroup.mem_top x
  have hperfect : commutator G = ⊤ := by
    rcases (Subgroup.commutator_normal (⊤ : Subgroup G) (⊤ : Subgroup G)).eq_bot_or_eq_top with h | h
    · let : IsMulCommutative G := (commutator_eq_bot_iff G).mp h
      exact False.elim (hnonab (fun x y => IsMulCommutative.is_comm.comm x y))
    · exact h
  refine ⟨hN, ?_⟩
  intro i
  rw [map_derivedSeries_eq hsurj]
  cases i with
  | zero => exact derivedSeries_zero G
  | succ i => rw [IsSimpleGroup.derivedSeries_succ, hperfect]

end Vtlean.Finitary
