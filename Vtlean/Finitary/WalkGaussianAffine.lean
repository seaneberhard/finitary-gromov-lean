import Vtlean.Finitary.GaussianAffine
import Vtlean.Finitary.WalkGaussianInformation

/-! # Affine proxy branches and actual walk entropy increments

Left translation of the actual branch PMF makes each orthogonal proxy an
affine image of the preceding walk. Its entropy is therefore exactly the
preceding entropy; the proved Gaussian continuity bound controls the error.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {G ι F : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- An affine orthogonal observable has the same smoothed entropy under the
actual walk started at the identity. -/
theorem generatorWalkGaussianEntropy_orthonormal_affine
    (b : OrthonormalBasis ι ℝ F) (S : Finset G) (hS : S.Nonempty) (n : ℕ)
    (u : G → F) (T : F ≃ₗᵢ[ℝ] F) (a : F) :
    generatorWalkGaussianEntropy S hS n (fun g j => b.repr (T (u g) + a) j) =
      generatorWalkGaussianEntropy S hS n (fun g j => b.repr (u g) j) :=
  finitePMFGaussianEntropy_orthonormal_affine b _ _ u T a

/-- Pulling back a branch by its first generator gives the actual preceding
PMF. Every affine orthogonal proxy branch thus has the preceding entropy. -/
theorem generatorWalkGaussianBranch_affine_proxy_entropy
    (b : OrthonormalBasis ι ℝ F) (S : Finset G) (hS : S.Nonempty) (n : ℕ)
    (u : G → F) (s : G) (T : F ≃ₗᵢ[ℝ] F) (a : F) :
    finitePMFGaussianEntropy (generatorWalk S hS n s)
      (generatorWalk_support_finite S hS n s)
      (fun g j => b.repr (T (u (s⁻¹ * g)) + a) j) =
        generatorWalkGaussianEntropy S hS n (fun g j => b.repr (u g) j) := by
  have hm : (generatorWalk S hS n 1).map (s * ·) = generatorWalk S hS n s :=
    (generatorWalk_eq_map_left S hS n s).symm
  have h := finitePMFGaussianEntropy_map (generatorWalk S hS n 1)
    (generatorWalk_support_finite S hS n 1) (s * ·) Measurable.of_discrete
    (hm.symm ▸ generatorWalk_support_finite S hS n s)
    (fun g j => b.repr (T (u (s⁻¹ * g)) + a) j)
  simp only [hm] at h
  have hf : ((fun g j => b.repr (T (u (s⁻¹ * g)) + a) j) ∘ (s * ·)) =
      (fun g j => b.repr (T (u g) + a) j) := by
    funext g j
    simp only [Function.comp_apply, inv_mul_cancel_left]
  rw [hf] at h
  exact h.trans (finitePMFGaussianEntropy_orthonormal_affine b _ _ u T a)

/-- The transport-error entropy inequality now has the preceding walk entropy
on its left side, and the actual preceding PMF in every coupling expectation. -/
theorem generatorWalkGaussianInformation_affine_increment
    (b : OrthonormalBasis ι ℝ F) (S : Finset G) (hS : S.Nonempty) (n : ℕ)
    (u w : G → F) (O : G → F ≃ₗᵢ[ℝ] F) (a : G → F) :
    generatorWalkGaussianEntropy S hS (n + 1) (fun g j => b.repr (u g) j) -
      generatorWalkGaussianEntropy S hS n (fun g j => b.repr (w g) j) ≥
      generatorWalkGaussianInformation S hS n (fun g j => b.repr (u g) j) -
        Real.sqrt (Fintype.card ι) * ((S.card : ℝ)⁻¹ * ∑ s ∈ S,
          Real.sqrt (∫ g, ‖O s (w g) + a s - u (s * g)‖ ^ 2
            ∂(generatorWalk S hS n 1).toMeasure)) := by
  have h := generatorWalkGaussianInformation_transport_entropy S hS n
    (fun g j => b.repr (u g) j)
    (fun s g j => b.repr (O s (w (s⁻¹ * g)) + a s) j)
  simp only [generatorWalkGaussianBranch_affine_proxy_entropy,
    Finset.sum_const, nsmul_eq_mul] at h
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul] at h
  have hcost (s : G) :
      (∫ g, ∑ j, (b.repr (O s (w (s⁻¹ * g)) + a s) j - b.repr (u g) j) ^ 2
        ∂(generatorWalk S hS n s).toMeasure) =
      ∫ g, ‖O s (w g) + a s - u (s * g)‖ ^ 2
        ∂(generatorWalk S hS n 1).toMeasure := by
    simp only [orthonormal_coordinates_sq_distance]
    rw [generatorWalk_eq_map_left]
    rw [integral_map_finite _ (generatorWalk_support_finite S hS n 1)]
    simp only [inv_mul_cancel_left]
  simp_rw [hcost] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For the actual centered representation walk the affine constants are its
proved branch means. They cancel exactly from the coupling error. -/
theorem projectedWalkGaussianInformation_affine_increment
    (b : OrthonormalBasis ι ℝ F) (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E) (O : G → F ≃ₗᵢ[ℝ] F) :
    generatorWalkGaussianEntropy S hS (n + 1)
        (fun g j => b.repr (P (centeredOrbit ρ S hS (n + 1) k g)) j) -
      generatorWalkGaussianEntropy S hS n
        (fun g j => b.repr (P (centeredOrbit ρ S hS n k g)) j) ≥
      generatorWalkGaussianInformation S hS n
        (fun g j => b.repr (P (centeredOrbit ρ S hS (n + 1) k g)) j) -
      Real.sqrt (Fintype.card ι) * ((S.card : ℝ)⁻¹ * ∑ s ∈ S,
        Real.sqrt (∫ g, ‖O s (P (centeredOrbit ρ S hS n k g)) -
          P (ρ s (centeredOrbit ρ S hS n k g))‖ ^ 2
            ∂(generatorWalk S hS n 1).toMeasure)) := by
  have h := generatorWalkGaussianInformation_affine_increment b S hS n
    (fun g => P (centeredOrbit ρ S hS (n + 1) k g))
    (fun g => P (centeredOrbit ρ S hS n k g)) O (fun s => P (walkBranchMean ρ S n k s))
  simpa only [centeredOrbit_left_translate, map_add, add_sub_add_right_eq_sub] using h

omit [Group G] [CompleteSpace E] [Fintype ι] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] in
/-- An operator error bound gives the genuine squared coupling budget under
any finitely supported group law. -/
theorem finitePMF_linear_displacement_budget
    (p : PMF G) (hp : p.support.Finite) (f : G → E) (A : E →L[ℝ] F)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hA : ‖A‖ ≤ δ)
    (henergy : (∫ g, ‖f g‖ ^ 2 ∂p.toMeasure) ≤ M) :
    (∫ g, ‖A (f g)‖ ^ 2 ∂p.toMeasure) ≤ δ ^ 2 * M := by
  have hnorm (g : G) : ‖A (f g)‖ ≤ δ * ‖f g‖ :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hsquare (g : G) : ‖A (f g)‖ ^ 2 ≤ δ ^ 2 * ‖f g‖ ^ 2 := by
    have h := sq_le_sq₀ (norm_nonneg (A (f g)))
      (mul_nonneg hδ (norm_nonneg (f g))) |>.mpr (hnorm g)
    simpa only [mul_pow] using h
  calc
    (∫ g, ‖A (f g)‖ ^ 2 ∂p.toMeasure) ≤
        ∫ g, δ ^ 2 * ‖f g‖ ^ 2 ∂p.toMeasure :=
      integral_mono (PMF.integrable_of_finite_support hp _)
        (PMF.integrable_of_finite_support hp _) hsquare
    _ = δ ^ 2 * (∫ g, ‖f g‖ ^ 2 ∂p.toMeasure) := integral_const_mul _ _
    _ ≤ δ ^ 2 * M := mul_le_mul_of_nonneg_left henergy (sq_nonneg _)

/-- A uniform operator approximation and an actual second-moment budget give
the manuscript-form entropy increment error `δ sqrt(D M)`. The orthogonal
maps and their operator approximation remain explicit geometric inputs. -/
theorem projectedWalkGaussianInformation_entropy_increment_of_operator_error
    (b : OrthonormalBasis ι ℝ F) (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E) (O : G → F ≃ₗᵢ[ℝ] F)
    {δ M : ℝ} (hδ : 0 ≤ δ)
    (happrox : ∀ s ∈ S, ‖(O s).toContinuousLinearEquiv.toContinuousLinearMap.comp P -
      P.comp (ρ s).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ δ)
    (henergy : (∫ g, ‖centeredOrbit ρ S hS n k g‖ ^ 2
      ∂(generatorWalk S hS n 1).toMeasure) ≤ M) :
    generatorWalkGaussianEntropy S hS (n + 1)
        (fun g j => b.repr (P (centeredOrbit ρ S hS (n + 1) k g)) j) -
      generatorWalkGaussianEntropy S hS n
        (fun g j => b.repr (P (centeredOrbit ρ S hS n k g)) j) ≥
      generatorWalkGaussianInformation S hS n
        (fun g j => b.repr (P (centeredOrbit ρ S hS (n + 1) k g)) j) -
      δ * Real.sqrt ((Fintype.card ι : ℝ) * M) := by
  have h := projectedWalkGaussianInformation_affine_increment b P ρ S hS n k O
  have hcost (s : G) (hs : s ∈ S) :
      Real.sqrt (∫ g, ‖O s (P (centeredOrbit ρ S hS n k g)) -
        P (ρ s (centeredOrbit ρ S hS n k g))‖ ^ 2
          ∂(generatorWalk S hS n 1).toMeasure) ≤ δ * Real.sqrt M := by
    have hc := finitePMF_linear_displacement_budget (generatorWalk S hS n 1)
      (generatorWalk_support_finite S hS n 1) (centeredOrbit ρ S hS n k)
      ((O s).toContinuousLinearEquiv.toContinuousLinearMap.comp P -
        P.comp (ρ s).toContinuousLinearEquiv.toContinuousLinearMap)
      hδ (happrox s hs) henergy
    have ht := Real.sqrt_le_sqrt hc
    simpa only [sub_apply, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, Real.sqrt_mul (sq_nonneg δ) M, Real.sqrt_sq hδ] using ht
  have hmean := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcost)
    (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) S.card))
  simp only [Finset.sum_const, nsmul_eq_mul] at hmean
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul] at hmean
  have herr := mul_le_mul_of_nonneg_left hmean (Real.sqrt_nonneg (Fintype.card ι))
  rw [Real.sqrt_mul (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) M]
  nlinarith

end Vtlean.Finitary
