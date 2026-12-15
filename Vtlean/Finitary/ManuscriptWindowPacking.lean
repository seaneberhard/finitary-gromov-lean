import Vtlean.Finitary.PackingUniformScale
import Vtlean.Finitary.FilteredWindowPacking

/-! # Packing at the manuscript radius from an actual geometric window

The top space is constructed, and all scalar interval and error conditions
are discharged from one logarithmic scale hypothesis. The seed, lower norm
budget, and actual adjacent geometric-window ratio remain explicit inputs.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace

variable {G E : Type*} [Group G] [DecidableEq G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

noncomputable local instance manuscriptPackingRealInner : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

/-- A normalized filtered seed, actual geometric window and degree-proportional
norm budget give an actual nonzero top space and a power-size separated subset
of the projected word-ball image. Spectral cutoff, rank, entropy, packing and all
scalar smallness conditions are conclusions rather than assumptions. -/
theorem filtered_geometricWindowGaussian_exists_manuscript_packing
    (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε) (x : E)
    (henergy : 2 * (⟪representationLaplacian ρ S (lowPassOp (representationLaplacian ρ S) ε x),
      lowPassOp (representationLaplacian ρ S) ε x⟫_ℂ).re = 1)
    {R d C K a : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ Real.log R) (hd : 1 ≤ d)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (ha : 0 < a) (haub : a ≤ 0.1)
    (hrub : (S.card : ℝ) ≤ 10 * d * Real.log R)
    (hscale : 10000000000 * (C + K + Real.log (d * Real.log R) + 1) ≤ a * Real.log R)
    (heps : ε ≤ R ^ (-0.78 : ℝ))
    (hnorm : (C * d)⁻¹ ≤ ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) ((R ^ a) ^ (6 : ℕ))‖)
    (hwindow : ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) (Real.sqrt (R ^ a))‖ ≤
      K * ‖geometricWalkEnergy (realRepresentation ρ) S hS
        (lowPassOp (representationLaplacian ρ S) ε x) ((R ^ a) ^ (6 : ℕ))‖) :
    let k := lowPassOp (representationLaplacian ρ S) ε x
    let A := geometricWalkEnergy (realRepresentation ρ) S hS k ((R ^ a) ^ (6 : ℕ))
    ∃ cut ∈ Set.Icc (‖A‖ / 2) (3 * ‖A‖ / 4),
      (∀ μ ∈ spectrum ℝ A, ‖A‖ ^ 2 / 64 ≤ |cut - μ|) ∧
      ∃ V : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ V,
        V = compactHighSpace A cut ∧ (1 : ℕ) ≤ Module.finrank ℝ V ∧
        (Module.finrank ℝ V : ℝ) ≤ 2 * (C * d) ∧
        ∃ I : Finset V, I ⊆ projectedWordBallImage V (realRepresentation ρ) S ⌊R ^ a / 2⌋₊ k ∧
          I.Nonempty ∧ (∀ u ∈ I, ∀ v ∈ I, u ≠ v → 3 < ‖u - v‖) ∧
          (R ^ a) ^ ((Module.finrank ℝ V : ℝ) / (2432 * K)) ≤ (I.card : ℝ) := by
  let k := lowPassOp (representationLaplacian ρ S) ε x
  let radius := R ^ a
  let A := geometricWalkEnergy (realRepresentation ρ) S hS k (radius ^ (6 : ℕ))
  have hr : 1 ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hρ : 1 ≤ radius := Real.one_le_rpow hR ha.le
  have hρp : 0 < radius := by linarith
  obtain ⟨_, hlogK, _⟩ := packing_manuscript_log_scale hR hL hd hr hC hK ha haub hrub hscale
  have hlog : 20 ≤ Real.log radius := by change 14000 * K ≤ Real.log radius at hlogK; linarith
  have hρtwo : 2 ≤ radius := by linarith [Real.log_le_sub_one_of_pos hρp]
  have ht : 2 ≤ radius ^ (6 : ℕ) := by
    apply hρtwo.trans
    calc radius = radius ^ (1 : ℕ) := by simp
      _ ≤ radius ^ (6 : ℕ) := pow_le_pow_right₀ hρ (by norm_num)
  obtain ⟨hE, _⟩ := filtered_real_energy_and_drift ρ S hS hsym hε x henergy
  obtain ⟨cut, hcut, hgap, V, hV, hVeq, _, hDnat, hDlam, _, _, _⟩ :=
    geometricWalkEnergy_exists_top_space (realRepresentation ρ) S hS k hE ht
  subst V
  let V := compactHighSpace A cut
  let : FiniteDimensional ℝ V := hV
  have hB : 0 < C * d := by positivity
  have hnormp : 0 < ‖A‖ := (inv_pos.mpr hB).trans_le hnorm
  have hbudget : 1 ≤ (C * d) * ‖A‖ := by
    have h := mul_le_mul_of_nonneg_left hnorm hB.le
    rw [mul_inv_cancel₀ hB.ne'] at h
    exact h
  have hDub : (Module.finrank ℝ V : ℝ) ≤ 2 * (C * d) := by
    apply hDlam.trans
    apply (div_le_iff₀ hnormp).mpr
    nlinarith
  have hD : (1 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hDnat
  have hguards := packing_scalar_guards_at_manuscript_radius hR hL hd hr hC hK ha haub
    hrub hscale hnorm hD hDub hε.le heps
  have hcutpos : 0 < cut := by linarith [hcut.1]
  let b := stdOrthonormalBasis ℝ V
  obtain ⟨I, hsub, hI, hsep, hcard⟩ := filtered_geometricWindowGaussian_exists_radius_packing
    ρ S hS hsym hε x henergy ht (by simpa using Real.sqrt_le_sqrt hρ)
    hcutpos (by linarith : 0 < K) hcut.1 b hgap hwindow radius hρ hguards.loglarge
    hguards.logscale hguards.lowerTime hguards.covdrift hguards.drift hguards.noise
    hguards.size hguards.defect hguards.leakage hguards.totalError
  exact ⟨cut, hcut, hgap, V, inferInstance, rfl, hDnat, hDub, I, hsub, hI, hsep, hcard⟩

end Vtlean.Finitary
