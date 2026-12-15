import Vtlean.Finitary.GapCompression

/-!
# Summing spectral-gap estimates into projection movement

Finite orthonormal sums give squared Hilbert–Schmidt bounds without imposing
finite dimension on the ambient Hilbert space.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A symmetric finite-rank operator controls the sum on any finite orthonormal family. -/
theorem sum_norm_apply_sq_le_finiteRankSquare {ι : Type*} [Fintype ι]
    (A : E →L[ℝ] E) (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap))
    (hs : A.IsSymmetric) (v : ι → E) (hv : Orthonormal ℝ v) :
    ∑ j, ‖A (v j)‖ ^ 2 ≤ finiteRankSquare A := by
  let W := LinearMap.range A.toLinearMap
  let b := stdOrthonormalBasis ℝ W
  have he (x : E) : ‖A x‖ ^ 2 = ∑ i, ⟪A (b i), x⟫_ℝ ^ 2 := by
    calc ‖A x‖ ^ 2 = ∑ i, ⟪(b i : E), A x⟫_ℝ ^ 2 :=
        (b.sum_sq_inner_right (⟨A x, x, rfl⟩ : W)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun t : ℝ => t ^ 2) (hs (b i) x).symm
  simp_rw [he]
  rw [Finset.sum_comm, finiteRankSquare_eq_sum_norm_sq A hs W le_rfl b]
  apply Finset.sum_le_sum
  intro i _
  simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
    hv.sum_inner_products_le (s := Finset.univ) (A (b i))

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- Parseval on a finite subspace plus the norm of the orthogonal remainder. -/
theorem norm_sq_eq_sum_coordinates_add_remainder {ι : Type*} [Fintype ι]
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (b : OrthonormalBasis ι ℝ W) (x : E) :
    ‖x‖ ^ 2 = (∑ j, ⟪(b j : E), x⟫_ℝ ^ 2) + ‖x - W.starProjection x‖ ^ 2 := by
  have h := W.norm_sq_eq_add_norm_sq_starProjection x
  have he : ‖W.starProjection x‖ ^ 2 = ∑ j, ⟪(b j : E), x⟫_ℝ ^ 2 := by
    have hb := b.sum_sq_inner_right (W.orthogonalProjectionOnto x)
    change ‖(W.orthogonalProjectionOnto x : E)‖ ^ 2 = _
    simpa only [Submodule.norm_coe, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using hb.symm
  rw [he] at h
  simpa only [Submodule.starProjection_orthogonal', sub_apply, one_apply_eq_self] using h

omit [CompleteSpace E] in
/-- A spectral gap controls the complete orthogonal remainder of a moved high
 eigenvector, including the infinite-dimensional zero eigenspace outside `W`. -/
theorem spectral_gap_moved_eigenvector_bound {ι : Type*} [Fintype ι]
    (A T : E →L[ℝ] E) (hA : A.IsSymmetric)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (hAW : LinearMap.range A.toLinearMap ≤ W) (b : OrthonormalBasis ι ℝ W)
    (μ : ι → ℝ) (he : ∀ j, A (b j) = μ j • (b j : E))
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (hUW : U ≤ W)
    {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (hQ : ∀ j, U.starProjection (b j : E) = if t ≤ μ j then (b j : E) else 0)
    (hgap : ∀ j, r ≤ |t - μ j|) (hzero : r ≤ |t|)
    (v : E) {ν : ℝ} (hv : A v = ν • v) (hν : t ≤ ν) (hgapv : r ≤ |t - ν|) :
    (2 * r) ^ 2 * ‖(1 - U.starProjection) (T v)‖ ^ 2 ≤ ‖(T * A - A * T) v‖ ^ 2 := by
  classical
  let y := T v
  let z := (1 - U.starProjection) y
  let c := (T * A - A * T) v
  have hc : c = ν • y - A y := by simp [c, y, sub_apply, mul_apply_eq_comp, hv]
  have hcoef (j) : ⟪(b j : E), z⟫_ℝ =
      if t ≤ μ j then 0 else ⟪(b j : E), y⟫_ℝ := by
    change ⟪(b j : E), y - U.starProjection y⟫_ℝ = _
    rw [inner_sub_right, ← U.inner_starProjection_left_eq_right, hQ]
    split_ifs <;> simp
  have hPWQ : W.starProjection (U.starProjection y) = U.starProjection y :=
    W.starProjection_eq_self_iff.mpr (hUW (U.starProjection_apply_mem y))
  have hPWA : W.starProjection (A y) = A y :=
    W.starProjection_eq_self_iff.mpr (hAW ⟨y, rfl⟩)
  have hzrem : z - W.starProjection z = y - W.starProjection y := by
    change (y - U.starProjection y) - W.starProjection (y - U.starProjection y) = _
    rw [map_sub, hPWQ]
    abel
  have hcrem : c - W.starProjection c = ν • (y - W.starProjection y) := by
    rw [hc, map_sub, map_smul, hPWA, smul_sub]
    abel
  have hcoeff (j) : (2 * r) ^ 2 * ⟪(b j : E), z⟫_ℝ ^ 2 ≤ ⟪(b j : E), c⟫_ℝ ^ 2 := by
    rw [hcoef]
    split_ifs with hj
    · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact sq_nonneg _
    · exact spectral_gap_coefficient_bound A T hA v (b j) hv (he j) hr
        (lt_of_not_ge hj) hν (hgap j) hgapv
  have hνgap : 2 * r ≤ ν := by
    simpa using gap_threshold_cross_eigenvalues ht hν (by simpa using hzero) hgapv
  have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * r by positivity) hνgap 2
  have hrem : (2 * r) ^ 2 * ‖z - W.starProjection z‖ ^ 2 ≤ ‖c - W.starProjection c‖ ^ 2 := by
    rw [hzrem, hcrem, norm_smul]
    simpa only [mul_pow, Real.norm_eq_abs, sq_abs] using
      mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖y - W.starProjection y‖)
  change (2 * r) ^ 2 * ‖z‖ ^ 2 ≤ ‖c‖ ^ 2
  rw [norm_sq_eq_sum_coordinates_add_remainder W b z,
    norm_sq_eq_sum_coordinates_add_remainder W b c, mul_add, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum (fun j _ => hcoeff j)) hrem

/-- The actual off-diagonal operator for a finite orthogonal compression. -/
noncomputable def projectionLeakage (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (T : E →L[ℝ] E) : E →L[ℝ] E := (1 - U.starProjection) * T * U.starProjection

/-- Squared leakage uses the adjoint product, valid for non-symmetric operators. -/
noncomputable def projectionLeakageSquare (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (T : E →L[ℝ] E) : ℝ :=
  finiteRankTrace ((projectionLeakage U T).adjoint * projectionLeakage U T)

/-- The adjoint product has range in the finite compressed space. -/
theorem projectionLeakage_adjoint_range (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (T : E →L[ℝ] E) :
    LinearMap.range ((projectionLeakage U T).adjoint * projectionLeakage U T).toLinearMap ≤ U := by
  have hAdj : (projectionLeakage U T).adjoint =
      U.starProjection * ((1 - U.starProjection) * T).adjoint := by
    have h := ContinuousLinearMap.adjoint_comp ((1 - U.starProjection) * T) U.starProjection
    rw [U.starProjection_isSymmetric.clm_adjoint_eq] at h
    exact h
  rintro _ ⟨x, rfl⟩
  change (projectionLeakage U T).adjoint (projectionLeakage U T x) ∈ U
  rw [hAdj]
  exact U.starProjection_apply_mem _

/-- Leakage trace is a sum of squared images on any finite containing basis. -/
theorem projectionLeakageSquare_eq_sum {ι : Type*} [Fintype ι]
    (U W : Submodule ℝ E) [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (hUW : U ≤ W) (b : OrthonormalBasis ι ℝ W) (T : E →L[ℝ] E) :
    projectionLeakageSquare U T = ∑ j, ‖projectionLeakage U T (b j)‖ ^ 2 := by
  rw [projectionLeakageSquare, finiteRankTrace_eq_sum_inner _ W
    ((projectionLeakage_adjoint_range U T).trans hUW) b]
  apply Finset.sum_congr rfl
  intro j _
  change ⟪(projectionLeakage U T).adjoint (projectionLeakage U T (b j)), (b j : E)⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

theorem projectionLeakageSquare_nonneg (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (T : E →L[ℝ] E) : 0 ≤ projectionLeakageSquare U T := by
  rw [projectionLeakageSquare_eq_sum U U le_rfl (stdOrthonormalBasis ℝ U) T]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- The full summed gap estimate for the actual orthogonal leakage operator. -/
theorem spectral_gap_projection_movement {ι : Type*} [Fintype ι]
    (A : E →L[ℝ] E) (hA : A.IsSymmetric)
    (hfinite : FiniteDimensional ℝ (LinearMap.range A.toLinearMap))
    (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (hAW : LinearMap.range A.toLinearMap ≤ W) (b : OrthonormalBasis ι ℝ W)
    (μ : ι → ℝ) (he : ∀ j, A (b j) = μ j • (b j : E))
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (hUW : U ≤ W)
    {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (hQ : ∀ j, U.starProjection (b j : E) = if t ≤ μ j then (b j : E) else 0)
    (hgap : ∀ j, r ≤ |t - μ j|) (hzero : r ≤ |t|) (T : E ≃ₗᵢ[ℝ] E) :
    (2 * r) ^ 2 * projectionLeakageSquare U T.toContinuousLinearEquiv.toContinuousLinearMap ≤
      finiteRankSquare (operatorConjugation T A - A) := by
  classical
  let C := T.toContinuousLinearEquiv.toContinuousLinearMap
  let D := operatorConjugation T A - A
  have hC (x : E) : (C * A - A * C) x = D (T x) := by
    simp [C, D, sub_apply, mul_apply_eq_comp]
  have hDsym : D.IsSymmetric := by
    intro x y
    change ⟪operatorConjugation T A x - A x, y⟫_ℝ = ⟪x, operatorConjugation T A y - A y⟫_ℝ
    rw [inner_sub_left, inner_sub_right]
    exact congrArg₂ (fun u v : ℝ => u - v) (operatorConjugation_symmetric T A hA x y) (hA x y)
  have hDfinite : FiniteDimensional ℝ (LinearMap.range D.toLinearMap) :=
    finiteDimensional_range_sub _ A (operatorConjugation_finiteDimensional_range T A hfinite) hfinite
  have hbT : Orthonormal ℝ (fun j => T (b j : E)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [T.inner_map_map]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hsingle (j) : (2 * r) ^ 2 * ‖projectionLeakage U C (b j)‖ ^ 2 ≤ ‖D (T (b j))‖ ^ 2 := by
    by_cases hj : t ≤ μ j
    · have h := spectral_gap_moved_eigenvector_bound A C hA W hAW b μ he U hUW ht hr
        hQ hgap hzero (b j) (he j) hj (hgap j)
      simpa only [projectionLeakage, mul_apply_eq_comp, hQ, ite_eq_left hj, hC] using h
    · simp only [projectionLeakage, mul_apply_eq_comp, hQ, ite_eq_right hj, map_zero, norm_zero,
        zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact sq_nonneg _
  rw [projectionLeakageSquare_eq_sum U W hUW b C, Finset.mul_sum]
  exact (Finset.sum_le_sum (fun j _ => hsingle j)).trans
    (sum_norm_apply_sq_le_finiteRankSquare D hDfinite hDsym _ hbT)

omit [CompleteSpace E] in
/-- Positive finite-rank operator norm is bounded by its trace. -/
theorem positive_norm_le_finiteRankTrace (A : E →L[ℝ] E)
    (hfinite : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) (hA : A.IsPositive) :
    ‖A‖ ≤ finiteRankTrace A := by
  have hn := finiteRankTrace_nonneg A hfinite hA
  have hs := (norm_sq_le_finiteRankSquare A hfinite hA.isSymmetric).trans
    (finiteRankSquare_le_trace_sq A hfinite hA)
  exact (sq_le_sq₀ (norm_nonneg _) hn).mp hs

/-- The operator-norm leakage is controlled by the correct adjoint-product trace. -/
theorem projectionLeakage_norm_sq_le (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (T : E →L[ℝ] E) : ‖projectionLeakage U T‖ ^ 2 ≤ projectionLeakageSquare U T := by
  let L := projectionLeakage U T
  have hfinite : FiniteDimensional ℝ (LinearMap.range (L.adjoint * L).toLinearMap) :=
    Submodule.finiteDimensional_of_le (projectionLeakage_adjoint_range U T)
  have hpos : (L.adjoint * L).IsPositive := ContinuousLinearMap.isPositive_adjoint_comp_self L
  have h := positive_norm_le_finiteRankTrace (L.adjoint * L) hfinite hpos
  have hn : ‖L.adjoint * L‖ = ‖L‖ ^ 2 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, CStarRing.norm_star_mul_self, pow_two]
  rw [hn] at h
  exact h

end Vtlean.Finitary
