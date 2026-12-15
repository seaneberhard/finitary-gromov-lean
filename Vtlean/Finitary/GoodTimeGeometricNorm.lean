import Vtlean.Finitary.TopEnergyNorm
import Vtlean.Finitary.CompressionScale
import Vtlean.Finitary.CovarianceWindow

/-! # The initial geometric norm budget from the actual good entropy time -/

namespace Vtlean.Finitary

/-- Original seed decay and the good-time upper scale discharge both the mean
defect and entropy-weighted drift budgets needed for the top energy norm. -/
theorem good_time_seed_defect_and_drift_small {R d r N ε θ : ℝ}
    (hR : 1 ≤ R) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hscale : 100000000 * (Real.log d + Real.log r + 1) ≤ Real.log R)
    (hN0 : 0 ≤ N) (hN : N ≤ R ^ (0.65 : ℝ))
    (hε0 : 0 ≤ ε) (hε : ε ≤ R ^ (-0.78 : ℝ)) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 40 * d) :
    2 * N ^ 2 * ε ^ 2 + ε ≤ 1 / 8 ∧ θ * N * ε ≤ 1 / 64 := by
  have hRp : 0 < R := by linarith
  obtain ⟨hc, hdR, _⟩ := compression_scale_factors hR hd hr hscale
  have hNE : N * ε ≤ R ^ (-0.13 : ℝ) := by
    have h := mul_le_rpow_add hRp hN0 hε0 hN hε
    norm_num at h ⊢
    exact h
  have hNE2 : N ^ 2 * ε ^ 2 ≤ R ^ (-0.26 : ℝ) := by
    have h := pow_le_pow_left₀ (mul_nonneg hN0 hε0) hNE 2
    rw [mul_pow, ← Real.rpow_natCast (R ^ _) 2, ← Real.rpow_mul hRp.le] at h
    norm_num at h ⊢
    exact h
  have hθR := entropy_rank_le_rpow hR hc (by linarith : 0 ≤ d) hdR hθ
  have hθNE : θ * (N * ε) ≤ R ^ ((0.002 : ℝ) + -0.13) :=
    mul_le_rpow_add hRp hθ0 (mul_nonneg hN0 hε0) hθR hNE
  have hsqsmall := negative_rpow_small hR hc (by norm_num : (0.001 : ℝ) ≤ 0.26)
  have hεsmall := negative_rpow_small hR hc (by norm_num : (0.001 : ℝ) ≤ 0.78)
  have hprodsmall := negative_rpow_small hR hc
    (by norm_num : (0.001 : ℝ) ≤ -((0.002 : ℝ) + -0.13))
  constructor <;> nlinarith

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace

variable {G E : Type*} [Group G] [DecidableEq G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

noncomputable local instance goodTimeGeometricRealInner : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

/-- The actual normalized filtered seed and actual good entropy time prove the
initial geometric norm budget, with the fixed coefficient `10240`. No inverse
trace, spectral compression, operator norm lower bound, or covariance window is
an input. -/
theorem filtered_geometric_initial_norm_of_good_time
    (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {ε : ℝ} (hε : 0 < ε) (x : E)
    (henergy : 2 * (⟪representationLaplacian ρ S (lowPassOp (representationLaplacian ρ S) ε x),
      lowPassOp (representationLaplacian ρ S) ε x⟫_ℂ).re = 1)
    {R d : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hscale : 100000000 * (Real.log d + Real.log S.card + 1) ≤ Real.log R)
    (heps : ε ≤ R ^ (-0.78 : ℝ)) (n : ℕ)
    (hnlo : R ^ (0.6 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
    (hnhi : ((n + 1 : ℕ) : ℝ) ≤ R ^ (0.65 : ℝ))
    (hgood : ((n + 1 : ℕ) : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n) ≤ 40 * d) :
    (10240 * d)⁻¹ ≤ ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) (R ^ (0.6 : ℝ))‖ := by
  let k := lowPassOp (representationLaplacian ρ S) ε x
  have hr : 1 ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hsmall := entropy_small_of_log_scale hR hd hr hscale hnlo hgood
  obtain ⟨hE, hξ⟩ := filtered_real_energy_and_drift ρ S hS hsym hε x henergy
  obtain ⟨he, hdrift⟩ := good_time_seed_defect_and_drift_small hR hd hr hscale
    (Nat.cast_nonneg (α := ℝ) (n + 1)) hnhi hε.le heps (by positivity : 0 ≤ 40 * d) le_rfl
  have hdefect := filtered_walkBranchMean_defect_bound ρ S hS hsym hε x henergy n
  have hnsq : (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ n)
  have hdefectsmall : (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      ‖realRepresentation ρ s k - k - walkBranchMean (realRepresentation ρ) S n k s‖ ^ 2 ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_right hnsq (sq_nonneg ε)
    exact hdefect.trans (by nlinarith)
  have hJ := averagedWalkEnergy_norm_ge_of_entropy_defect (realRepresentation ρ)
    S hS hsym h1 hgen k n hE hξ (by linarith : 1 ≤ 40 * d) hgood hsmall hdefectsmall hdrift
  obtain ⟨hc, _, _⟩ := compression_scale_factors hR hd hr hscale
  have hNlarge : 100000 ≤ ((n + 1 : ℕ) : ℝ) := hc.trans
    ((Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (0.001 : ℝ) ≤ 0.6)).trans hnlo)
  have hN : 2 ≤ n + 1 := by exact_mod_cast (show (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by linarith)
  have hgeo := geometricWalkEnergy_norm_ge_cesaro_at_earlier_time (realRepresentation ρ)
    S hS k hN (Real.one_le_rpow hR (by norm_num : (0 : ℝ) ≤ 0.6)) hnlo
  calc (10240 * d)⁻¹ = (1 / (64 * (40 * d))) / 4 := by field_simp; ring
    _ ≤ ‖averagedWalkEnergy (realRepresentation ρ) S hS k (n + 1)‖ / 4 :=
      div_le_div_of_nonneg_right hJ (by norm_num)
    _ ≤ _ := hgeo

end Vtlean.Finitary
