import Vtlean.Finitary.ProjectionMovement

/-!
# Full finite-time covariance compression for the actual walk

The dimension, retained generator energy, and averaged squared leakage are
proved for a single orthogonal projection. Scale smallness remains explicit.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped InnerProductSpace

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Average the full gap estimate using the proved covariance invariance. -/
theorem averagedWalkEnergy_projection_movement {ι : Type*} [Fintype ι]
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E) (n : ℕ)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (hAW : LinearMap.range (averagedWalkEnergy ρ S hS k n).toLinearMap ≤ W)
    (b : OrthonormalBasis ι ℝ W) (μ : ι → ℝ)
    (he : ∀ j, averagedWalkEnergy ρ S hS k n (b j) = μ j • (b j : E))
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (hUW : U ≤ W)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hQ : ∀ j, U.starProjection (b j : E) = if t ≤ μ j then (b j : E) else 0)
    (hgap : ∀ j, r ≤ |t - μ j|) (hzero : r ≤ |t|) :
    (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      projectionLeakageSquare U (ρ s).toContinuousLinearEquiv.toContinuousLinearMap ≤
        (2 / (n : ℝ)) / (2 * r) ^ 2 := by
  have hs (s : G) := spectral_gap_projection_movement (averagedWalkEnergy ρ S hS k n)
    (averagedWalkEnergy_positive ρ S hS k n).isSymmetric
    (averagedWalkEnergy_finiteDimensional_range ρ S hS k n) W hAW b μ he U hUW ht hr.le hQ hgap hzero (ρ s)
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s (_ : s ∈ S) => hs s))
    (show (0 : ℝ) ≤ (S.card : ℝ)⁻¹ by positivity)
  have hinv := averagedWalkEnergy_hilbertSchmidt_invariance ρ S hS k henergy n
  have hscaled : (2 * r) ^ 2 * ((S.card : ℝ)⁻¹ * ∑ s ∈ S,
      projectionLeakageSquare U (ρ s).toContinuousLinearEquiv.toContinuousLinearMap) ≤ 2 / (n : ℝ) := by
    calc _ = (S.card : ℝ)⁻¹ * ∑ s ∈ S,
        (2 * r) ^ 2 * projectionLeakageSquare U (ρ s).toContinuousLinearEquiv.toContinuousLinearMap := by
          rw [← Finset.mul_sum]; ring
      _ ≤ _ := hsum.trans hinv
  apply (le_div_iff₀ (show 0 < (2 * r) ^ 2 by positivity)).mpr
  nlinarith

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- An averaged squared leakage bound controls each generator in operator norm. -/
theorem projectionLeakage_norm_sq_le_of_average
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] {C : ℝ}
    (havg : (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      projectionLeakageSquare U (ρ s).toContinuousLinearEquiv.toContinuousLinearMap ≤ C)
    {s : G} (hs : s ∈ S) :
    ‖projectionLeakage U (ρ s).toContinuousLinearEquiv.toContinuousLinearMap‖ ^ 2 ≤ S.card * C := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hsum := mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg (α := ℝ) S.card)
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] at hsum
  exact (projectionLeakage_norm_sq_le U _).trans
    ((Finset.single_le_sum (fun g _ => projectionLeakageSquare_nonneg U
      (ρ g).toContinuousLinearEquiv.toContinuousLinearMap) hs).trans hsum)

variable [DecidableEq G]

/-- The complete covariance-compression conclusion, for one constructed projection.
The explicit shift smallness and entropy smallness are the remaining scale inputs. -/
theorem exists_walk_spectral_compression (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (k : E) (n : ℕ)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {ε : ℝ} (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2)
    (hsmall : (S.card : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n) ≤ 1 / 2)
    (hscale : effectiveRankShift ρ S hS k n ε *
      max (((n + 1 : ℕ) : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n)) 1 ≤
        1 / 1000) :
    let η := max (((n + 1 : ℕ) : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n)) 1
    ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
      averagedWalkEnergy ρ S hS k (n + 1) * U.starProjection =
        U.starProjection * averagedWalkEnergy ρ S hS k (n + 1) ∧
      0 < Module.finrank ℝ U ∧ (Module.finrank ℝ U : ℝ) ≤ 1000 * η ∧
      finiteRankTrace ((1 - U.starProjection) * walkEnergyAt ρ S hS k 1) ≤ 1 / 10 ∧
      9 / 10 ≤ finiteRankTrace (U.starProjection * walkEnergyAt ρ S hS k 1) ∧
      (S.card : ℝ)⁻¹ * ∑ s ∈ S,
        projectionLeakageSquare U (ρ s).toContinuousLinearEquiv.toContinuousLinearMap ≤
          32 * (1000 * η) ^ 4 / ((n + 1 : ℕ) : ℝ) := by
  let A := averagedWalkEnergy ρ S hS k (n + 1)
  let p := PMF.uniformOfFinset S hS
  let f := fun s => ρ s k - k
  let W := secondMomentCompressionSpace A p f
  let η := max (((n + 1 : ℕ) : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n)) 1
  let a := 1 / (1000 * η)
  have hη : 1 ≤ η := le_max_right _ _
  have hηpos : 0 < η := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hε : 0 ≤ ε := by nlinarith [sq_nonneg ‖orbitAverage ρ S k - k‖]
  have hθ := effectiveRankShift_pos ρ S hS k n hε
  have heq : pmfSecondMoment p f = walkEnergyAt ρ S hS k 1 := by simp [p, f, walkEnergyAt]
  have hrank := effectiveRankShift_trace_bound ρ S hS hsym h1 hgen k n henergy hξ hsmall
  obtain ⟨hW, t, ht, b, μ, he, _, hz, hg, U, hU, hUW, hcomm, hdim, hQ, hlost⟩ :=
    exists_secondMoment_gap_compression A (averagedWalkEnergy_positive ρ S hS k (n + 1))
      (averagedWalkEnergy_finiteDimensional_range ρ S hS k (n + 1))
      (averagedWalkEnergy_trace_one ρ S hS k henergy (Nat.succ_pos n)) p (by simp [p]) f
      hθ hη hscale (by rw [heq]; exact hrank)
  rw [heq] at hlost
  have htotal := walkEnergyAt_trace_one ρ S hS k henergy 1
  have hretain := starProjection_trace_add_complement U _ (walkEnergyAt_finiteDimensional_range ρ S hS k 1)
  rw [htotal] at hretain
  refine ⟨U, hU, hcomm, ?_, hdim, hlost, ?_, ?_⟩
  · apply finrank_pos_of_complement_trace_lt U (walkEnergyAt ρ S hS k 1)
    rw [htotal]
    linarith
  · linarith
  · have hm := averagedWalkEnergy_projection_movement ρ S hS k (n + 1) henergy W
      (range_le_secondMomentCompressionSpace A p f) b μ he U hUW (ha.trans_le ht.1)
      (show 0 < a ^ 2 / 8 by positivity) hQ hg hz
    apply hm.trans_eq
    dsimp [a]
    field_simp
    ring

end Vtlean.Finitary
