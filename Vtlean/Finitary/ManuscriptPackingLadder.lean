import Vtlean.Finitary.PackingTimeLadder
import Vtlean.Finitary.ManuscriptWindowPacking

/-! # Selecting an actual manuscript covariance window and its packing

The only remaining analytic input beyond the normalized filtered seed and
manuscript scale condition is the initial geometric operator norm budget.
The window ratio, spectral top space, scalar guards and packing are constructed.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace

variable {G E : Type*} [Group G] [DecidableEq G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

noncomputable local instance packingLadderRealInner : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

/-- Select a genuine covariance window on the manuscript time ladder, construct
its nonzero spectral top space, and prove actual rank-dependent packing there.
Neither the window nor any scalar smallness condition is assumed. -/
theorem exists_manuscript_ladder_packing
    (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε) (x : E)
    (henergy : 2 * (⟪representationLaplacian ρ S (lowPassOp (representationLaplacian ρ S) ε x),
      lowPassOp (representationLaplacian ρ S) ε x⟫_ℂ).re = 1)
    {R d C : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ Real.log R) (hd : 1 ≤ d) (hC : 1 ≤ C)
    {n : ℕ} (hn : 0 < n) (hrub : (S.card : ℝ) ≤ 10 * d * Real.log R)
    (hscale : packingLadderScaleConstant C n * ((C * d) ^ (1 / (n : ℝ)) +
      Real.log (d * Real.log R) + 1) ≤ Real.log R)
    (heps : ε ≤ R ^ (-0.78 : ℝ))
    (hnorm : (C * d)⁻¹ ≤ ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) (R ^ (0.6 : ℝ))‖) :
    let K := (C * d) ^ (1 / (n : ℝ))
    let k := lowPassOp (representationLaplacian ρ S) ε x
    ∃ i < n,
      let radius := packingLadderRadius R i
      let A := geometricWalkEnergy (realRepresentation ρ) S hS k (packingLadderTime R i)
      ∃ cut ∈ Set.Icc (‖A‖ / 2) (3 * ‖A‖ / 4),
        (∀ μ ∈ spectrum ℝ A, ‖A‖ ^ 2 / 64 ≤ |cut - μ|) ∧
        ∃ V : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ V,
          V = compactHighSpace A cut ∧ (1 : ℕ) ≤ Module.finrank ℝ V ∧
          (Module.finrank ℝ V : ℝ) ≤ 2 * (C * d) ∧
          ∃ I : Finset V, I ⊆ projectedWordBallImage V (realRepresentation ρ) S ⌊radius / 2⌋₊ k ∧
            I.Nonempty ∧ (∀ u ∈ I, ∀ v ∈ I, u ≠ v → 3 < ‖u - v‖) ∧
            radius ^ ((Module.finrank ℝ V : ℝ) / (2432 * K)) ≤ (I.card : ℝ) := by
  let k := lowPassOp (representationLaplacian ρ S) ε x
  let K := (C * d) ^ (1 / (n : ℝ))
  have hB : 1 ≤ C * d := by nlinarith
  have hBp : 0 < C * d := by linarith
  have hK : 1 ≤ K := Real.one_le_rpow hB (by positivity : 0 ≤ 1 / (n : ℝ))
  have hraw := packing_ladder_scale_of_log_radius hC hK
    (Real.log_nonneg (by nlinarith : 1 ≤ d * Real.log R)) n hscale
  have hr : 1 ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have htime := packing_ladder_time_bounds hR hL hd hr hC hK hrub hraw
  have hstart : (C * d)⁻¹ ≤ ‖geometricWalkEnergy (realRepresentation ρ) S hS k
      (packingLadderTime R 0)‖ := by
    rw [packingLadderTime_zero (by linarith : 0 ≤ R)]
    exact hnorm
  obtain ⟨hE, _⟩ := filtered_real_energy_and_drift ρ S hS hsym hε x henergy
  obtain ⟨i, hi, hwindow⟩ := geometricWalkEnergy_exists_window (realRepresentation ρ)
    S hS k hE (packingLadderTime R) hn hBp hstart (by linarith [(htime n le_rfl).1])
  have hinorm : (C * d)⁻¹ ≤ ‖geometricWalkEnergy (realRepresentation ρ) S hS k
      (packingLadderTime R i)‖ := geometricWalkEnergy_lower_in_time_ladder
    (realRepresentation ρ) S hS k hstart (by linarith [(htime i hi.le).1]) (htime i hi.le).2
  have hwindow' : ‖geometricWalkEnergy (realRepresentation ρ) S hS k
      (Real.sqrt (packingLadderRadius R i))‖ ≤
      K * ‖geometricWalkEnergy (realRepresentation ρ) S hS k (packingLadderTime R i)‖ := by
    simpa only [packingLadderTime_succ (by linarith : 0 ≤ R)] using hwindow
  obtain ⟨ha, haub⟩ := packingRadiusExponent_bounds i
  refine ⟨i, hi, ?_⟩
  exact filtered_geometricWindowGaussian_exists_manuscript_packing ρ S hS hsym hε x henergy
    hR hL hd hC hK ha haub hrub (packing_ladder_scale_uniform hR hi.le hraw)
    heps hinorm hwindow'

end Vtlean.Finitary
