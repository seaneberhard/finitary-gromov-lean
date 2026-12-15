import Vtlean.Finitary.EntropySummation
import Vtlean.Finitary.FiniteImagePacking
import Vtlean.Finitary.FilteredWindowEntropy
import Vtlean.Finitary.GaussianPMFLogCover

/-! # Entropy produces actual separated points in the projected word-ball image

The Gaussian lower bound fixes the starting entropy. Translation invariance
identifies centered walk entropy with the displacement observable. A maximal
finite separated subset covers the actual image and bounds its entropy above.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace

variable {α ι : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]

theorem finitePMFGaussianEntropy_ge_gaussian (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) :
    (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ≤
      finitePMFGaussianEntropy p hp u :=
  gaussianMixtureEntropy_ge_gaussian_explicit _ _ (fun _ => ENNReal.toReal_nonneg)
    (finitePMF_support_weights_sum p hp)

variable {G E : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem orthogonalWalkGaussianEntropy_ge_gaussian
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E) :
    (Module.finrank ℝ V : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ≤
      orthogonalWalkGaussianEntropy V b ρ S hS n k := by
  simpa only [orthogonalWalkGaussianEntropy, generatorWalkGaussianEntropy,
    ← Module.finrank_eq_card_basis b.toBasis] using
    finitePMFGaussianEntropy_ge_gaussian (generatorWalk S hS n 1)
      (generatorWalk_support_finite S hS n 1)
      (fun g j => b.repr (V.orthogonalProjectionOnto (centeredOrbit ρ S hS n k g)) j)

/-- The actual centered entropy equals the entropy of the projected orbit
displacements; their observables differ by a fixed translation. -/
theorem orthogonalWalkGaussianEntropy_eq_displacement
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E) :
    orthogonalWalkGaussianEntropy V b ρ S hS n k =
      generatorWalkGaussianEntropy S hS n
        (fun g j => b.repr (V.orthogonalProjectionOnto (ρ g k - k)) j) := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  have h := generatorWalkGaussianEntropy_orthonormal_affine b S hS n
    (fun g => V.orthogonalProjectionOnto (ρ g k - k)) (LinearIsometryEquiv.refl ℝ V)
    (V.orthogonalProjectionOnto (k - (orbitAverage ρ S ^ n) k))
  have he (g : G) : V.orthogonalProjectionOnto (centeredOrbit ρ S hS n k g) =
      (LinearIsometryEquiv.refl ℝ V) (V.orthogonalProjectionOnto (ρ g k - k)) +
        V.orthogonalProjectionOnto (k - (orbitAverage ρ S ^ n) k) := by
    change V.orthogonalProjectionOnto (centeredOrbit ρ S hS n k g) =
      V.orthogonalProjectionOnto (ρ g k - k) +
        V.orthogonalProjectionOnto (k - (orbitAverage ρ S ^ n) k)
    simp only [centeredOrbit_eq, map_sub]
    abel
  simpa only [orthogonalWalkGaussianEntropy, he] using h

variable [DecidableEq G]

/-- The actual finite image, with classical image deduplication. -/
noncomputable def projectedWordBallImage (V : Submodule ℝ E) [CompleteSpace V]
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (N : ℕ) (k : E) : Finset V := by
  classical
  exact (wordBall S N).image (fun g => V.orthogonalProjectionOnto (ρ g k - k))

/-- Construct an actual separated subset of the projected word-ball image.
Its closed-radius balls cover the image, so its cardinality bounds entropy. -/
theorem orthogonalWalkGaussianEntropy_exists_separated_cover
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n N : ℕ) (hnN : n ≤ N) (k : E) {r : ℝ} (hr : 0 ≤ r) :
    ∃ I : Finset V,
      I ⊆ projectedWordBallImage V ρ S N k ∧
      I.Nonempty ∧ (∀ u ∈ I, ∀ v ∈ I, u ≠ v → r < ‖u - v‖) ∧
      orthogonalWalkGaussianEntropy V b ρ S hS n k -
        (Module.finrank ℝ V : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ≤
        Real.log (I.card : ℝ) + r ^ 2 / 2 := by
  classical
  let f := fun g => V.orthogonalProjectionOnto (ρ g k - k)
  let T := (wordBall S N).image f
  have hT : T.Nonempty := ⟨f 1, Finset.mem_image.mpr ⟨1, wordBall_one_mem S N, rfl⟩⟩
  obtain ⟨I, hsub, hI, hsep, hcover⟩ := exists_finite_separated_cover T hT hr
  let : Nonempty I := hI.to_subtype
  have hc := finitePMFGaussianEntropy_orthonormal_log_cover b
    (generatorWalk S hS n 1) (generatorWalk_support_finite S hS n 1) f
    (fun y : I => y.val) r (fun g hg => by
      have hgN := wordBall_mono S hnN (generatorWalk_support_wordBall S hS n hg)
      obtain ⟨y, hy, hgy⟩ := hcover (f g) (Finset.mem_image.mpr ⟨g, hgN, rfl⟩)
      exact ⟨⟨y, hy⟩, by simpa only [dist_eq_norm] using hgy⟩)
  refine ⟨I, hsub, hI, fun u hu v hv huv => ?_, ?_⟩
  · simpa only [dist_eq_norm] using hsep u hu v hv huv
  · rw [orthogonalWalkGaussianEntropy_eq_displacement]
    simpa only [generatorWalkGaussianEntropy, ← Module.finrank_eq_card_basis b.toBasis,
      Fintype.card_coe] using hc.2.1.trans hc.2.2

/-- An actual smoothed-entropy lower bound produces actual separated points,
not just a lower bound on an abstract covering number. -/
theorem orthogonalWalkGaussianEntropy_exists_entropy_packing
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n N : ℕ) (hnN : n ≤ N) (k : E) {r A : ℝ} (hr : 0 ≤ r)
    (hgain : A ≤ orthogonalWalkGaussianEntropy V b ρ S hS n k -
      (Module.finrank ℝ V : ℝ) / 2 * (1 + Real.log (2 * Real.pi))) :
    ∃ I : Finset V,
      I ⊆ projectedWordBallImage V ρ S N k ∧
      I.Nonempty ∧ (∀ u ∈ I, ∀ v ∈ I, u ≠ v → r < ‖u - v‖) ∧
      Real.exp (A - r ^ 2 / 2) ≤ (I.card : ℝ) := by
  obtain ⟨I, hsub, hI, hsep, hc⟩ :=
    orthogonalWalkGaussianEntropy_exists_separated_cover V b ρ S hS n N hnN k hr
  have hlog : A - r ^ 2 / 2 ≤ Real.log (I.card : ℝ) := by linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by exact_mod_cast Finset.card_pos.mpr hI : (0 : ℝ) < I.card)] at hexp
  exact ⟨I, hsub, hI, hsep, hexp⟩

/-- The checked harmonic entropy sum and actual word-ball support give
rank-dependent separated packing from the listed actual entropy increments. -/
theorem orthogonalWalkGaussian_exists_packing_of_rank_increments
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (v : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (a b N : ℕ) (hab : a ≤ b) (hbN : b ≤ N) (k : E)
    {K δ r : ℝ} (hK : 0 < K) (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    (hinc : ∀ n ∈ Finset.Ico a b,
      (Module.finrank ℝ V : ℝ) / (304 * ((n + 1 : ℕ) : ℝ) * K) -
        2 * δ * Real.sqrt (3 * (Module.finrank ℝ V : ℝ) * (n : ℝ)) ≤
      orthogonalWalkGaussianEntropy V v ρ S hS (n + 1) k -
        orthogonalWalkGaussianEntropy V v ρ S hS n k) :
    ∃ I : Finset V,
      I ⊆ projectedWordBallImage V ρ S N k ∧
      I.Nonempty ∧ (∀ u ∈ I, ∀ w ∈ I, u ≠ w → r < ‖u - w‖) ∧
      Real.exp ((Module.finrank ℝ V : ℝ) / (304 * K) *
        (Real.log ((b : ℝ) + 1) - Real.log ((a : ℝ) + 1)) -
        2 * δ * (b : ℝ) * Real.sqrt (3 * (Module.finrank ℝ V : ℝ) * (b : ℝ)) -
        r ^ 2 / 2) ≤ (I.card : ℝ) := by
  have hf (n : ℕ) : (Module.finrank ℝ V : ℝ) / (304 * K) / ((n : ℝ) + 1) =
      (Module.finrank ℝ V : ℝ) / (304 * ((n + 1 : ℕ) : ℝ) * K) := by
    rw [div_div]
    congr 1
    push_cast
    ring
  have hgain := entropy_above_reference_of_rank_increments
    (fun n => orthogonalWalkGaussianEntropy V v ρ S hS n k) hab
    (by positivity : 0 ≤ (Module.finrank ℝ V : ℝ) / (304 * K))
    (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ V)) hδ
    (orthogonalWalkGaussianEntropy_ge_gaussian V v ρ S hS a k)
    (fun n hn => by rw [hf]; exact hinc n hn)
  exact orthogonalWalkGaussianEntropy_exists_entropy_packing V v ρ S hS b N hbN k hr hgain

end Vtlean.Finitary
