import Vtlean.Finitary.FiniteRankTrace

/-!
# Hilbert–Schmidt quadratic forms for self-adjoint finite-rank operators

`finiteRankSquare A` is `tr(A * A)`. The squared Hilbert–Schmidt interpretation
and nonnegativity require symmetry; no such claim is made for general operators.
All finite-dimensional arguments take place in a subspace containing the range.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The trace quadratic form; on symmetric finite-rank operators this is the
squared Hilbert–Schmidt norm. -/
noncomputable def finiteRankSquare (A : E →L[ℝ] E) : ℝ := finiteRankTrace (A * A)

theorem finiteDimensional_range_add (A B : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap))
    (hB : FiniteDimensional ℝ (LinearMap.range B.toLinearMap)) :
    FiniteDimensional ℝ (LinearMap.range (A + B).toLinearMap) :=
  Submodule.finiteDimensional_of_le (LinearMap.range_add_le A.toLinearMap B.toLinearMap)

theorem finiteDimensional_range_sub (A B : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap))
    (hB : FiniteDimensional ℝ (LinearMap.range B.toLinearMap)) :
    FiniteDimensional ℝ (LinearMap.range (A - B).toLinearMap) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B]
  exact finiteDimensional_range_add _ _ hA (finiteDimensional_range_smul B hB (-1))

theorem finiteRankTrace_sub (A B : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap))
    (hB : FiniteDimensional ℝ (LinearMap.range B.toLinearMap)) :
    finiteRankTrace (A - B) = finiteRankTrace A - finiteRankTrace B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B,
    finiteRankTrace_add _ _ hA (finiteDimensional_range_smul B hB (-1)),
    finiteRankTrace_smul B hB]
  ring

/-- The Hilbert–Schmidt squared-norm formula on any finite containing space. -/
theorem finiteRankSquare_eq_sum_norm_sq {ι : Type*} [Fintype ι]
    (A : E →L[ℝ] E) (hA : A.IsSymmetric) (W : Submodule ℝ E)
    [FiniteDimensional ℝ W] (hr : LinearMap.range A.toLinearMap ≤ W)
    (b : OrthonormalBasis ι ℝ W) :
    finiteRankSquare A = ∑ j, ‖A (b j)‖ ^ 2 := by
  rw [finiteRankSquare, finiteRankTrace_eq_sum_inner (A * A) W
    ((LinearMap.range_comp_le_range A.toLinearMap A.toLinearMap).trans hr) b]
  apply Finset.sum_congr rfl
  intro j _
  change ⟪A (A (b j)), (b j : E)⟫_ℝ = _
  exact (hA (A (b j)) (b j)).trans (real_inner_self_eq_norm_sq _)

theorem finiteRankSquare_nonneg (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) (hs : A.IsSymmetric) :
    0 ≤ finiteRankSquare A := by
  rw [finiteRankSquare_eq_sum_norm_sq A hs (LinearMap.range A.toLinearMap) le_rfl
    (stdOrthonormalBasis ℝ (LinearMap.range A.toLinearMap))]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem finiteRankSquare_smul (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) (c : ℝ) :
    finiteRankSquare (c • A) = c ^ 2 * finiteRankSquare A := by
  rw [finiteRankSquare, smul_mul_smul, finiteRankTrace_smul _
    (finiteDimensional_range_mul_left A A hA)]
  simp [finiteRankSquare, pow_two]

/-- Polarization, proved by finite-rank trace linearity and cyclicity. -/
theorem finiteRankSquare_sub (A B : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap))
    (hB : FiniteDimensional ℝ (LinearMap.range B.toLinearMap)) :
    finiteRankSquare (A - B) = finiteRankSquare A + finiteRankSquare B -
      2 * finiteRankTrace (A * B) := by
  have he : (A - B) * (A - B) = (A * A + B * B) - (A * B + B * A) := by noncomm_ring
  rw [finiteRankSquare, he, finiteRankTrace_sub _ _
    (finiteDimensional_range_add _ _ (finiteDimensional_range_mul_left A A hA)
      (finiteDimensional_range_mul_left B B hB))
    (finiteDimensional_range_add _ _ (finiteDimensional_range_mul_left A B hA)
      (finiteDimensional_range_mul_left B A hB)),
    finiteRankTrace_add _ _ (finiteDimensional_range_mul_left A A hA)
      (finiteDimensional_range_mul_left B B hB),
    finiteRankTrace_add _ _ (finiteDimensional_range_mul_left A B hA)
      (finiteDimensional_range_mul_left B A hB), finiteRankTrace_mul_comm B A hB hA]
  simp only [finiteRankSquare]
  ring

/-- Restriction preserves positivity when the whole range lies in the subspace. -/
theorem operatorOnSubspace_positive (A : E →L[ℝ] E) (hA : A.IsPositive)
    (W : Submodule ℝ E) (hr : LinearMap.range A.toLinearMap ≤ W) :
    (operatorOnSubspace A W hr).IsPositive := by
  refine ⟨?_, ?_⟩
  · intro x y
    exact hA.isSymmetric (x : E) (y : E)
  · intro x
    exact hA.re_inner_nonneg_left (x : E)

/-- A positive finite-rank operator satisfies the Hilbert–Schmidt/trace bound. -/
theorem finiteRankSquare_le_trace_sq (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) (hp : A.IsPositive) :
    finiteRankSquare A ≤ finiteRankTrace A ^ 2 := by
  let W := LinearMap.range A.toLinearMap
  let T := operatorOnSubspace A W le_rfl
  have ht : T.IsPositive := operatorOnSubspace_positive A hp W le_rfl
  let b := ht.isSymmetric.eigenvectorBasis rfl
  let v := ht.isSymmetric.eigenvalues rfl
  have he (j : Fin (Module.finrank ℝ W)) : A (b j) = v j • (b j : E) :=
    congrArg (fun x : W => (x : E)) (ht.isSymmetric.apply_eigenvectorBasis rfl j)
  have hn (j : Fin (Module.finrank ℝ W)) : ‖(b j : E)‖ = 1 := b.norm_eq_one j
  rw [finiteRankSquare_eq_sum_norm_sq A hp.isSymmetric W le_rfl b,
    finiteRankTrace_eq_sum_inner A W le_rfl b]
  simp_rw [he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hn, one_pow, mul_one,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => ht.nonneg_eigenvalues rfl j)

/-- Trace pairing with a positive finite-rank operator is bounded by the
operator norm and its trace. Positivity of the first factor gives the lower bound. -/
theorem finiteRankTrace_mul_bounds (A B : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap))
    (hB : FiniteDimensional ℝ (LinearMap.range B.toLinearMap))
    (hpA : A.IsPositive) (hpB : B.IsPositive) :
    0 ≤ finiteRankTrace (A * B) ∧ finiteRankTrace (A * B) ≤ ‖A‖ * finiteRankTrace B := by
  let W := LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap
  have hAW : LinearMap.range A.toLinearMap ≤ W := le_sup_left
  have hBW : LinearMap.range B.toLinearMap ≤ W := le_sup_right
  have hAB : LinearMap.range (A * B).toLinearMap ≤ W :=
    (LinearMap.range_comp_le_range B.toLinearMap A.toLinearMap).trans hAW
  let T := operatorOnSubspace B W hBW
  have ht : T.IsPositive := operatorOnSubspace_positive B hpB W hBW
  let b := ht.isSymmetric.eigenvectorBasis rfl
  let v := ht.isSymmetric.eigenvalues rfl
  have he (j : Fin (Module.finrank ℝ W)) : B (b j) = v j • (b j : E) :=
    congrArg (fun x : W => (x : E)) (ht.isSymmetric.apply_eigenvectorBasis rfl j)
  have hv (j : Fin (Module.finrank ℝ W)) : 0 ≤ v j := ht.nonneg_eigenvalues rfl j
  have hn (j : Fin (Module.finrank ℝ W)) : ‖(b j : E)‖ = 1 := b.norm_eq_one j
  have hab : finiteRankTrace (A * B) = ∑ j, v j * ⟪A (b j), (b j : E)⟫_ℝ := by
    rw [finiteRankTrace_eq_sum_inner (A * B) W hAB b]
    apply Finset.sum_congr rfl
    intro j _
    change ⟪A (B (b j)), (b j : E)⟫_ℝ = _
    rw [he, map_smul, real_inner_smul_left]
  have hb : finiteRankTrace B = ∑ j, v j := by
    rw [finiteRankTrace_eq_sum_inner B W hBW b]
    simp_rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  rw [hab, hb]
  constructor
  · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hv j) (hpA.inner_nonneg_left _))
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hi : ⟪A (b j), (b j : E)⟫_ℝ ≤ ‖A‖ := by
      calc ⟪A (b j), (b j : E)⟫_ℝ ≤ ‖A (b j)‖ * ‖(b j : E)‖ := real_inner_le_norm _ _
        _ ≤ (‖A‖ * ‖(b j : E)‖) * ‖(b j : E)‖ :=
          mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
        _ = ‖A‖ := by rw [hn]; ring
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hi (hv j)

variable [CompleteSpace E]

/-- Orthogonal conjugation preserves symmetry. -/
theorem operatorConjugation_symmetric (U : E ≃ₗᵢ[ℝ] E) (A : E →L[ℝ] E)
    (hA : A.IsSymmetric) : (operatorConjugation U A).IsSymmetric := by
  intro x y
  change ⟪U (A (U.symm x)), y⟫_ℝ = ⟪x, U (A (U.symm y))⟫_ℝ
  calc ⟪U (A (U.symm x)), y⟫_ℝ = ⟪A (U.symm x), U.symm y⟫_ℝ := U.inner_map_eq_flip _ _
    _ = ⟪U.symm x, A (U.symm y)⟫_ℝ := hA _ _
    _ = ⟪x, U (A (U.symm y))⟫_ℝ := by
      simpa using (U.inner_map_map (U.symm x) (A (U.symm y))).symm

/-- Orthogonal conjugation preserves the trace quadratic form. -/
theorem finiteRankSquare_conjugation (U : E ≃ₗᵢ[ℝ] E) (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) :
    finiteRankSquare (operatorConjugation U A) = finiteRankSquare A := by
  have he : operatorConjugation U A * operatorConjugation U A =
      operatorConjugation U (A * A) := by ext x; simp [mul_apply_eq_comp]
  rw [finiteRankSquare, he, finiteRankTrace_conjugation U (A * A)
    (finiteDimensional_range_mul_left A A hA)]
  rfl

end Vtlean.Finitary
