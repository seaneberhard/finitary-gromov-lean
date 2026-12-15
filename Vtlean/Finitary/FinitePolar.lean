import Vtlean.Finitary.SpectralCompression

/-! # Quantitative orthogonal polar factors in finite dimension

Diagonalizing the actual Gram operator constructs the normalized image basis.
No polar factor or inverse square root is supplied as an assumption.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Normalizing the images of a Gram eigenbasis gives an orthonormal family. -/
theorem gram_eigenbasis_normalized_image_orthonormal
    (U : F →L[ℝ] F) (b : OrthonormalBasis ι ℝ F) (μ : ι → ℝ)
    (hμ : ∀ i, 0 < μ i)
    (he : ∀ i, U.adjoint (U (b i)) = μ i • b i) :
    Orthonormal ℝ (fun i => (Real.sqrt (μ i))⁻¹ • U (b i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [real_inner_smul_left, real_inner_smul_right,
    ← ContinuousLinearMap.adjoint_inner_right, he j, real_inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal i j]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, mul_one]
    have hs := Real.sq_sqrt (hμ i).le
    have hn : Real.sqrt (μ i) ≠ 0 := (Real.sqrt_pos.mpr (hμ i)).ne'
    field_simp
    nlinarith
  · simp only [hij, ite_false, mul_zero]

/-- A finite-dimensional contraction whose Gram quadratic form differs from
the identity by at most `ε<1` has an actual orthogonal polar factor, at operator
distance at most `ε`. The positive polar remainder is part of the conclusion. -/
theorem exists_orthogonal_polar_of_norm_bounds (U : F →L[ℝ] F) {ε : ℝ}
    (hε : 0 ≤ ε) (hεlt : ε < 1)
    (hlower : ∀ x, (1 - ε) * ‖x‖ ^ 2 ≤ ‖U x‖ ^ 2)
    (hupper : ∀ x, ‖U x‖ ^ 2 ≤ ‖x‖ ^ 2) :
    ∃ O : F ≃ₗᵢ[ℝ] F,
      ((O : F →L[ℝ] F).adjoint.comp U).IsPositive ∧ ‖U - (O : F →L[ℝ] F)‖ ≤ ε := by
  classical
  have hA := ContinuousLinearMap.isPositive_adjoint_comp_self U
  let b := hA.isSymmetric.eigenvectorBasis rfl
  let μ := hA.isSymmetric.eigenvalues rfl
  have he (i) : U.adjoint (U (b i)) = μ i • b i :=
    hA.isSymmetric.apply_eigenvectorBasis rfl i
  have hnorm (i) : ‖U (b i)‖ ^ 2 = μ i := by
    rw [U.apply_norm_sq_eq_inner_adjoint_left]
    change ⟪U.adjoint (U (b i)), b i⟫_ℝ = μ i
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one,
      one_pow, mul_one]
  have hbds (i) : 1 - ε ≤ μ i ∧ μ i ≤ 1 := by
    have hl := hlower (b i)
    have hu := hupper (b i)
    rw [b.norm_eq_one, one_pow, mul_one, hnorm] at hl
    rw [b.norm_eq_one, one_pow, hnorm] at hu
    exact ⟨hl, hu⟩
  have hμ (i) : 0 < μ i := by have h := (hbds i).1; linarith
  let c := fun i => (Real.sqrt (μ i))⁻¹ • U (b i)
  have hc : Orthonormal ℝ c := gram_eigenbasis_normalized_image_orthonormal U b μ hμ he
  obtain ⟨d, hd⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ F = Fintype.card (Fin (Module.finrank ℝ F)))
    (s := Set.univ) (hc.comp (fun i : (Set.univ : Set (Fin (Module.finrank ℝ F))) => i.val)
      Subtype.val_injective)
  have hdall (i) : d i = c i := hd i (Set.mem_univ i)
  let O := b.equiv d (Equiv.refl _)
  have hOb (i) : O (b i) = d i := b.equiv_apply_basis d (Equiv.refl _) i
  have hUb (i) : U (b i) = Real.sqrt (μ i) • d i := by
    rw [hdall]
    change U (b i) = Real.sqrt (μ i) • ((Real.sqrt (μ i))⁻¹ • U (b i))
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hμ i)).ne', one_smul]
  have hpolar : ((O : F →L[ℝ] F).adjoint.comp U) =
      ∑ i, Real.sqrt (μ i) • rankOne ℝ (b i) (b i) := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.adjoint_eq_symm]
    change O.symm (U (b i)) = (∑ j, Real.sqrt (μ j) • rankOne ℝ (b j) (b j)) (b i)
    rw [hUb, map_smul, ← hOb, LinearIsometryEquiv.symm_apply_apply]
    simp [sum_apply, smul_apply, rankOne_apply, orthonormal_iff_ite.mp b.orthonormal]
  have hsq (i) : (Real.sqrt (μ i) - 1) ^ 2 ≤ ε ^ 2 := by
    have hs := Real.sq_sqrt (hμ i).le
    have hp := Real.sqrt_nonneg (μ i)
    have hl := (hbds i).1
    have hu := (hbds i).2
    have hroot : Real.sqrt (μ i) ≤ 1 := by nlinarith
    have hrootlo : μ i ≤ Real.sqrt (μ i) := by nlinarith
    nlinarith
  refine ⟨O, ?_, ?_⟩
  · rw [hpolar]
    exact ContinuousLinearMap.isPositive_sum _ (fun i _ =>
      (isPositive_rankOne_self (b i)).smul_of_nonneg (Real.sqrt_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ hε
    intro x
    have hx : (U - (O : F →L[ℝ] F)) x =
        ∑ i, (b.repr x i * (Real.sqrt (μ i) - 1)) • d i := by
      conv_lhs => rw [← b.sum_repr x]
      simp only [map_sum, map_smul, sub_apply]
      change (∑ i, b.repr x i • (U (b i) - O (b i))) = _
      apply Finset.sum_congr rfl
      intro i _
      rw [hUb, hOb, mul_smul, sub_smul, one_smul]
    have hnormsum (q : Fin (Module.finrank ℝ F) → ℝ) :
        ‖∑ i, q i • d i‖ ^ 2 = ∑ i, (q i) ^ 2 := by
      simpa [real_inner_self_eq_norm_sq, pow_two] using
        d.orthonormal.inner_sum q q Finset.univ
    have hbound : ‖(U - (O : F →L[ℝ] F)) x‖ ^ 2 ≤ ε ^ 2 * ‖x‖ ^ 2 := by
      rw [hx, hnormsum, ← b.sum_sq_inner_right, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_pow, ← OrthonormalBasis.repr_apply_apply]
      nlinarith [mul_le_mul_of_nonneg_left (hsq i) (sq_nonneg (b.repr x i))]
    have hnonneg := mul_nonneg hε (norm_nonneg x)
    have hs := (sq_le_sq₀ (norm_nonneg _) hnonneg).mp (by simpa only [mul_pow] using hbound)
    exact hs

end Vtlean.Finitary
