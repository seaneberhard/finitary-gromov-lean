import Vtlean.Finitary.ProjectedEntropyPacking
import Vtlean.Finitary.PackingWindowScale

/-! # Uniform filtered-window scalar budgets and actual rank-dependent packing -/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace

/-- Endpoint scalar budgets imply every scalar input of the actual entropy
increment throughout the integer window. No analytic conclusion is assumed. -/
theorem filteredWindowScalar_inputs_uniform {p M n : ℕ} (hn : n ∈ Finset.Ico p M)
    {ε r K lam D : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r) (hKL : 0 ≤ K * lam)
    (hcovdrift : (M : ℝ) * ε ≤ K * lam) (hdrift : (M : ℝ) * ε ≤ 1)
    (hnoise : 1 ≤ ((p + 1 : ℕ) : ℝ) * K * lam)
    (hsize : 2 * r * (1 + (2 * (M : ℝ) ^ 2 * ε ^ 2 + ε)) ≤
      9 * ((p + 1 : ℕ) : ℝ) * K * lam)
    (hdefectsmall : 2 * (M : ℝ) ^ 2 * ε ^ 2 + ε ≤ D * lam / 8) :
    ((n + 1 : ℕ) : ℝ) * ε ≤ K * lam ∧ (n : ℝ) * ε ≤ 1 ∧
      1 ≤ ((n + 1 : ℕ) : ℝ) * K * lam ∧
      2 * r * (1 + (2 * (n : ℝ) ^ 2 * ε ^ 2 + ε)) ≤
        9 * ((n + 1 : ℕ) : ℝ) * K * lam ∧
      2 * (n : ℝ) ^ 2 * ε ^ 2 + ε ≤ D * lam / 8 := by
  have hnM : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2.le
  have hnM' : ((n + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_Ico.mp hn).2
  have hpn : ((p + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Finset.mem_Ico.mp hn).1 1
  have he : 2 * (n : ℝ) ^ 2 * ε ^ 2 + ε ≤ 2 * (M : ℝ) ^ 2 * ε ^ 2 + ε := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) hnM 2
    have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg ε)
    nlinarith
  have hmono := mul_le_mul_of_nonneg_right hpn hKL
  have hmean := mul_le_mul_of_nonneg_left (add_le_add_left he 1)
    (by positivity : 0 ≤ 2 * r)
  refine ⟨(mul_le_mul_of_nonneg_right hnM' hε).trans hcovdrift,
    (mul_le_mul_of_nonneg_right hnM hε).trans hdrift, ?_, ?_, he.trans hdefectsmall⟩
  · nlinarith
  · nlinarith


variable {G E ι : Type*} [Group G] [DecidableEq G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Fintype ι]

noncomputable local instance windowPackingRealInner : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

/-- Endpoint scalar conditions yield actual separated points in the projected
word-ball image of the actual normalized filtered seed. The entropy increments,
Gaussian reference lower bound, harmonic sum, cover, and cardinality bound are
all proved internally; no entropy or packing conclusion is assumed. -/
theorem filtered_geometricWindowGaussian_exists_packing
    (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε) (x : E)
    (henergy : 2 * (⟪representationLaplacian ρ S (lowPassOp (representationLaplacian ρ S) ε x),
      lowPassOp (representationLaplacian ρ S) ε x⟫_ℂ).re = 1)
    {t lo a K : ℝ} (ht : 2 ≤ t) (hlo : 1 ≤ lo) (ha : 0 < a) (hK : 0 < K)
    (hcut : ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖ / 2 ≤ a)
    [FiniteDimensional ℝ (compactHighSpace (geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t) a)]
    (b : OrthonormalBasis ι ℝ (compactHighSpace (geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t) a))
    (hgap : ∀ μ ∈ spectrum ℝ (geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t),
      ‖geometricWalkEnergy (realRepresentation ρ) S hS
        (lowPassOp (representationLaplacian ρ S) ε x) t‖ ^ 2 / 64 ≤ |a - μ|)
    (hwindow : ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) lo‖ ≤
      K * ‖geometricWalkEnergy (realRepresentation ρ) S hS
        (lowPassOp (representationLaplacian ρ S) ε x) t‖)
    (p M N : ℕ) (hp : 2 ≤ p) (hpM : p ≤ M) (hMN : M ≤ N) (hplo : lo ≤ (p : ℝ))
    (hcovdrift : (M : ℝ) * ε ≤ K * ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖)
    (hdrift : (M : ℝ) * ε ≤ 1)
    (hnoise : 1 ≤ ((p + 1 : ℕ) : ℝ) * K * ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖)
    (hsize : 2 * (S.card : ℝ) * (1 + (2 * (M : ℝ) ^ 2 * ε ^ 2 + ε)) ≤
      9 * ((p + 1 : ℕ) : ℝ) * K * ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖)
    (hdefectsmall : 2 * (M : ℝ) ^ 2 * ε ^ 2 + ε ≤ (Module.finrank ℝ (compactHighSpace (geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t) a) : ℝ) * ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖ / 8)
    (hleaksmall : 128 * Real.sqrt (S.card : ℝ) / (‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖ ^ 2 * Real.sqrt t) ≤ 1 / 2) :
    let k := lowPassOp (representationLaplacian ρ S) ε x
    let A := geometricWalkEnergy (realRepresentation ρ) S hS k t
    let V := compactHighSpace A a
    let δ := 128 * Real.sqrt (S.card : ℝ) / (‖A‖ ^ 2 * Real.sqrt t)
    ∃ I : Finset V, I ⊆ projectedWordBallImage V (realRepresentation ρ) S N k ∧
      I.Nonempty ∧ (∀ u ∈ I, ∀ v ∈ I, u ≠ v → 3 < ‖u - v‖) ∧
      Real.exp ((Module.finrank ℝ V : ℝ) / (304 * K) *
        (Real.log ((M : ℝ) + 1) - Real.log ((p : ℝ) + 1)) -
        2 * δ * (M : ℝ) * Real.sqrt (3 * (Module.finrank ℝ V : ℝ) * (M : ℝ)) - 9 / 2) ≤
          (I.card : ℝ) := by
  let k := lowPassOp (representationLaplacian ρ S) ε x
  let A := geometricWalkEnergy (realRepresentation ρ) S hS k t
  let V := compactHighSpace A a
  let δ := 128 * Real.sqrt (S.card : ℝ) / (‖A‖ ^ 2 * Real.sqrt t)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hinc (n : ℕ) (hn : n ∈ Finset.Ico p M) :
      (Module.finrank ℝ V : ℝ) / (304 * ((n + 1 : ℕ) : ℝ) * K) -
        2 * δ * Real.sqrt (3 * (Module.finrank ℝ V : ℝ) * (n : ℝ)) ≤
      orthogonalWalkGaussianEntropy V b (realRepresentation ρ) S hS (n + 1) k -
        orthogonalWalkGaussianEntropy V b (realRepresentation ρ) S hS n k := by
    obtain ⟨hcov, hwalk, hgauss, hbranch, hdefect⟩ := filteredWindowScalar_inputs_uniform hn
      hε.le (Nat.cast_nonneg (α := ℝ) S.card) (by positivity : 0 ≤ K * ‖A‖)
      hcovdrift hdrift hnoise hsize hdefectsmall
    have hpn : p ≤ n := (Finset.mem_Ico.mp hn).1
    have hnlo : lo ≤ (n : ℝ) := hplo.trans (by exact_mod_cast hpn)
    exact filtered_geometricWindowGaussian_entropy_increment ρ S hS hsym hε x henergy
      ht hlo ha hK hcut b hgap hwindow n (hp.trans hpn) hnlo
      hcov hwalk hgauss hbranch hdefect hleaksmall
  have hpack := orthogonalWalkGaussian_exists_packing_of_rank_increments V b
    (realRepresentation ρ) S hS p M N hpM hMN k hK hδ (by norm_num : (0 : ℝ) ≤ 3) hinc
  simpa only [show (3 : ℝ) ^ 2 / 2 = 9 / 2 by norm_num] using hpack

/-- The rounded real-radius window yields actual radius-three separated points
with a power cardinality bound. All interval and entropy conclusions are proved;
only the listed seed, cutoff/window, and scalar scale conditions remain inputs. -/
theorem filtered_geometricWindowGaussian_exists_radius_packing
    (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε) (x : E)
    (henergy : 2 * (⟪representationLaplacian ρ S (lowPassOp (representationLaplacian ρ S) ε x),
      lowPassOp (representationLaplacian ρ S) ε x⟫_ℂ).re = 1)
    {t lo a K : ℝ} (ht : 2 ≤ t) (hlo : 1 ≤ lo) (ha : 0 < a) (hK : 0 < K)
    (hcut : ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖ / 2 ≤ a)
    [FiniteDimensional ℝ (compactHighSpace (geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t) a)]
    (b : OrthonormalBasis ι ℝ (compactHighSpace (geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t) a))
    (hgap : ∀ μ ∈ spectrum ℝ (geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t),
      ‖geometricWalkEnergy (realRepresentation ρ) S hS
        (lowPassOp (representationLaplacian ρ S) ε x) t‖ ^ 2 / 64 ≤ |a - μ|)
    (hwindow : ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) lo‖ ≤
      K * ‖geometricWalkEnergy (realRepresentation ρ) S hS
        (lowPassOp (representationLaplacian ρ S) ε x) t‖)
    (radius : ℝ) (hradius : 1 ≤ radius) (hlog : 20 ≤ Real.log radius)
    (hscale : 14000 * K ≤ Real.log radius) (hplo : lo ≤ ((⌈2 * Real.sqrt radius⌉₊ - 1 : ℕ) : ℝ))
    (hcovdrift : (⌊radius / 2⌋₊ : ℝ) * ε ≤ K * ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖)
    (hdrift : (⌊radius / 2⌋₊ : ℝ) * ε ≤ 1)
    (hnoise : 1 ≤ (((⌈2 * Real.sqrt radius⌉₊ - 1 : ℕ) + 1 : ℕ) : ℝ) * K * ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖)
    (hsize : 2 * (S.card : ℝ) * (1 + (2 * (⌊radius / 2⌋₊ : ℝ) ^ 2 * ε ^ 2 + ε)) ≤
      9 * (((⌈2 * Real.sqrt radius⌉₊ - 1 : ℕ) + 1 : ℕ) : ℝ) * K * ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖)
    (hdefectsmall : 2 * (⌊radius / 2⌋₊ : ℝ) ^ 2 * ε ^ 2 + ε ≤ (Module.finrank ℝ (compactHighSpace (geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t) a) : ℝ) * ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖ / 8)
    (hleaksmall : 128 * Real.sqrt (S.card : ℝ) / (‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖ ^ 2 * Real.sqrt t) ≤ 1 / 2)
    (hsumerror : 2 * (128 * Real.sqrt (S.card : ℝ) / (‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖ ^ 2 * Real.sqrt t)) *
      (⌊radius / 2⌋₊ : ℝ) * Real.sqrt (3 * (Module.finrank ℝ (compactHighSpace (geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t) a) : ℝ) * (⌊radius / 2⌋₊ : ℝ)) ≤ 1) :
    let k := lowPassOp (representationLaplacian ρ S) ε x
    let V := compactHighSpace (geometricWalkEnergy (realRepresentation ρ) S hS k t) a
    ∃ I : Finset V, I ⊆ projectedWordBallImage V (realRepresentation ρ) S ⌊radius / 2⌋₊ k ∧
      I.Nonempty ∧ (∀ u ∈ I, ∀ v ∈ I, u ≠ v → 3 < ‖u - v‖) ∧
      radius ^ ((Module.finrank ℝ V : ℝ) / (2432 * K)) ≤ (I.card : ℝ) := by
  let k := lowPassOp (representationLaplacian ρ S) ε x
  let V := compactHighSpace (geometricWalkEnergy (realRepresentation ρ) S hS k t) a
  let p := ⌈2 * Real.sqrt radius⌉₊ - 1
  let M := ⌊radius / 2⌋₊
  obtain ⟨hp, hpM, _, _⟩ := packing_window_log_gap hradius hlog
  obtain ⟨I, hsub, hI, hsep, hcard⟩ := filtered_geometricWindowGaussian_exists_packing
    ρ S hS hsym hε x henergy ht hlo ha hK hcut b hgap hwindow p M M hp hpM.le le_rfl
    hplo hcovdrift hdrift hnoise hsize hdefectsmall hleaksmall
  have hDnat : 1 ≤ Module.finrank ℝ V := by
    by_contra h
    have hz : Module.finrank ℝ V = 0 := by omega
    change 2 * (M : ℝ) ^ 2 * ε ^ 2 + ε ≤
      (Module.finrank ℝ V : ℝ) * _ / 8 at hdefectsmall
    rw [hz, Nat.cast_zero, zero_mul, zero_div] at hdefectsmall
    have he : 0 < 2 * (M : ℝ) ^ 2 * ε ^ 2 + ε :=
      add_pos_of_nonneg_of_pos (by positivity) hε
    linarith
  have hD : (1 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hDnat
  exact ⟨I, hsub, hI, hsep,
    packing_card_rpow_of_entropy_bound hradius hlog hD hK hscale hsumerror hcard⟩

end Vtlean.Finitary
