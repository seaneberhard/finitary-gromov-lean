import Vtlean.Finitary.CayleyEntropy
import Vtlean.Finitary.SeedSpace
import Vtlean.PMFLemmas

/-!
# Orbit means for the finite-generator product walk

All expectations below are Bochner integrals against the actual product-walk
PMF. Finite support supplies integrability, without a countability assumption
on the group or a finite-dimensional assumption on the representation.
-/

namespace Vtlean.Finitary

open MeasureTheory
open scoped ENNReal

variable {G : Type*} [Group G]

theorem generatorWalk_support_finite (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (x : G) : (generatorWalk S hS n x).support.Finite := by
  induction n with
  | zero => simp [generatorWalk]
  | succ n ih =>
      rw [generatorWalk, PMF.support_bind]
      apply Set.Finite.biUnion ih
      intro y _
      rw [PMF.support_map, PMF.support_uniformOfFinset]
      exact S.finite_toSet.image _

/-- Decompose by the first step, although the defining recursion appends the last. -/
theorem generatorWalk_succ_first (S : Finset G) (hS : S.Nonempty) (n : ℕ) (x : G) :
    generatorWalk S hS (n + 1) x =
      ((PMF.uniformOfFinset S hS).map (x * ·)).bind (generatorWalk S hS n) := by
  induction n generalizing x with
  | zero => simp [generatorWalk]
  | succ n ih =>
      rw [generatorWalk, ih, PMF.bind_bind]
      rfl

variable [MeasurableSpace G] [DiscreteMeasurableSpace G]

section Integrals
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [Group G] in
/-- Uniform finite averaging, including vector-valued functions. -/
theorem integral_uniform_generators (S : Finset G) (hS : S.Nonempty) (f : G → E) :
    ∫ s, f s ∂(PMF.uniformOfFinset S hS).toMeasure =
      (S.card : ℝ)⁻¹ • ∑ s ∈ S, f s := by
  rw [PMF.integral_eq_sum_of_support_subset (s := S) (by simp)]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp [PMF.uniformOfFinset_apply, hs]

omit [Group G] [CompleteSpace E] in
/-- Change of variables for finite-support PMFs. -/
theorem integral_map_finite (p : PMF G) (hp : p.support.Finite) (q : G → G) (f : G → E) :
    ∫ x, f x ∂(p.map q).toMeasure = ∫ x, f (q x) ∂p.toMeasure := by
  have hmap : (p.map q).support.Finite := by rw [PMF.support_map]; exact hp.image q
  have hf := (PMF.integrable_of_finite_support hmap f).aestronglyMeasurable
  rw [← PMF.toMeasure_map q p (Measurable.of_discrete)] at hf ⊢
  exact integral_map (Measurable.of_discrete.aemeasurable) hf

/-- The finite-mixture tower identity for the first generator. -/
theorem generatorWalk_integral_succ_first (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (x : G) (f : G → E) :
    ∫ g, f g ∂(generatorWalk S hS (n + 1) x).toMeasure =
      (S.card : ℝ)⁻¹ • ∑ s ∈ S, ∫ g, f g ∂(generatorWalk S hS n (x * s)).toMeasure := by
  rw [generatorWalk_succ_first, PMF.integral_bind]
  · rw [integral_map_finite _ (by simp), integral_uniform_generators]
  · rw [PMF.support_map, PMF.support_uniformOfFinset]
    exact S.finite_toSet.image _
  · exact generatorWalk_support_finite S hS n

end Integrals

section Representation
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- The averaging operator for either a real or complex isometric representation. -/
noncomputable def orbitAverage (ρ : G →* E ≃ₗᵢ[𝕜] E) (S : Finset G) : E →L[𝕜] E :=
  (S.card : ℝ)⁻¹ • ∑ s ∈ S, (ρ s).toContinuousLinearEquiv.toContinuousLinearMap

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] [CompleteSpace E] in
@[simp] theorem orbitAverage_apply (ρ : G →* E ≃ₗᵢ[𝕜] E) (S : Finset G) (k : E) :
    orbitAverage ρ S k = (S.card : ℝ)⁻¹ • ∑ s ∈ S, ρ s k := by
  simp [orbitAverage]

/-- The actual walk's orbit mean is the power of its averaging operator. -/
theorem generatorWalk_orbit_mean (ρ : G →* E ≃ₗᵢ[𝕜] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (x : G) (k : E) :
    ∫ g, ρ g k ∂(generatorWalk S hS n x).toMeasure = ρ x ((orbitAverage ρ S ^ n) k) := by
  induction n generalizing x k with
  | zero => simp [generatorWalk, PMF.toMeasure_pure]
  | succ n ih =>
      rw [generatorWalk_integral_succ_first]
      simp_rw [ih, map_mul]
      change (S.card : ℝ)⁻¹ • ∑ s ∈ S, ρ x (ρ s ((orbitAverage ρ S ^ n) k)) = _
      rw [← map_sum]
      have hsmul (a : ℝ) (z : E) : ρ x (a • z) = a • ρ x z :=
        (ρ x).toLinearEquiv.toLinearMap.map_smul_of_tower a z
      rw [← hsmul]
      rw [← orbitAverage_apply, pow_succ', mul_apply_eq_comp]

/-- The centered orbit uses its actual probabilistic mean. -/
noncomputable def centeredOrbit (ρ : G →* E ≃ₗᵢ[𝕜] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k : E) (g : G) : E :=
  ρ g k - ∫ x, ρ x k ∂(generatorWalk S hS n 1).toMeasure

theorem centeredOrbit_eq (ρ : G →* E ≃ₗᵢ[𝕜] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k : E) (g : G) :
    centeredOrbit ρ S hS n k g = ρ g k - (orbitAverage ρ S ^ n) k := by
  simp [centeredOrbit, generatorWalk_orbit_mean]

omit [IsScalarTower ℝ 𝕜 E] in
theorem centeredOrbit_mean_zero (ρ : G →* E ≃ₗᵢ[𝕜] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k : E) :
    ∫ g, centeredOrbit ρ S hS n k g ∂(generatorWalk S hS n 1).toMeasure = 0 := by
  simp only [centeredOrbit]
  rw [integral_sub (PMF.integrable_of_finite_support (generatorWalk_support_finite S hS n 1) _)
    (integrable_const _)]
  simp

/-- The branch after fixing the first generator has the claimed centered mean.
This is an identity of integrals against explicit branch laws. -/
theorem centeredOrbit_branch_mean (ρ : G →* E ≃ₗᵢ[𝕜] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k : E) (s : G) :
    ∫ g, centeredOrbit ρ S hS (n + 1) k g ∂(generatorWalk S hS n s).toMeasure =
      ρ s ((orbitAverage ρ S ^ n) k) - (orbitAverage ρ S ^ (n + 1)) k := by
  simp only [centeredOrbit_eq]
  rw [integral_sub (PMF.integrable_of_finite_support (generatorWalk_support_finite S hS n s) _)
    (integrable_const _), generatorWalk_orbit_mean]
  simp

omit [IsScalarTower ℝ 𝕜 E] in
/-- The first-step branch means average to zero, with exactly the walk weights. -/
theorem centeredOrbit_branch_average_zero (ρ : G →* E ≃ₗᵢ[𝕜] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k : E) :
    (S.card : ℝ)⁻¹ • ∑ s ∈ S,
      ∫ g, centeredOrbit ρ S hS (n + 1) k g ∂(generatorWalk S hS n s).toMeasure = 0 := by
  have h := generatorWalk_integral_succ_first S hS n 1 (centeredOrbit ρ S hS (n + 1) k)
  simpa only [one_mul, centeredOrbit_mean_zero] using h.symm

end Representation

section FilteredSeed
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
noncomputable local instance walkRealInner : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

open scoped InnerProductSpace

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] [CompleteSpace E] in
/-- The probabilistic averaging operator is the previously constructed `1-Δ`. -/
theorem orbitAverage_eq_one_sub_laplacian (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G) :
    orbitAverage ρ S = 1 - representationLaplacian ρ S := by
  simp [orbitAverage, representationLaplacian]

/-- The filtered mean-defect bound now applies to actual first-step branch
expectations of the product walk, rather than only to an operator expression. -/
theorem filtered_walk_mean_defect_bound (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G)
    (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε) (x : E)
    (henergy : 2 * (⟪representationLaplacian ρ S (lowPassOp (representationLaplacian ρ S) ε x),
      lowPassOp (representationLaplacian ρ S) ε x⟫_ℂ).re = 1) (n : ℕ) :
    let f := lowPassOp (representationLaplacian ρ S) ε x
    ∫ s, ‖ρ s f - f -
      ∫ g, centeredOrbit ρ S hS (n + 1) f g ∂(generatorWalk S hS n s).toMeasure‖ ^ 2
      ∂(PMF.uniformOfFinset S hS).toMeasure ≤ 2 * (n : ℝ) ^ 2 * ε ^ 2 + ε := by
  dsimp only
  rw [integral_uniform_generators]
  simp only [centeredOrbit_branch_mean, orbitAverage_eq_one_sub_laplacian, smul_eq_mul]
  let A := representationLaplacian ρ S
  let P := 1 - A
  let f := lowPassOp A ε x
  have hterm (s : G) : ρ s f - f - (ρ s ((P ^ n) f) - (P ^ (n + 1)) f) =
      ρ s (f - (P ^ n) f) - (f - (P ^ n) f) + (P ^ n) (-A f) := by
    have hpow : (P ^ (n + 1)) f = (P ^ n) f + (P ^ n) (-A f) := by
      rw [pow_succ, mul_apply_eq_comp]
      change (P ^ n) ((1 - A) f) = _
      simp [sub_eq_add_neg]
    rw [map_sub, hpow]
    abel
  change (S.card : ℝ)⁻¹ * ∑ s ∈ S,
    ‖ρ s f - f - (ρ s ((P ^ n) f) - (P ^ (n + 1)) f)‖ ^ 2 ≤ _
  simp_rw [hterm]
  exact filtered_mean_defect_bound ρ S hS hsym hε x henergy n

end FilteredSeed

end Vtlean.Finitary
