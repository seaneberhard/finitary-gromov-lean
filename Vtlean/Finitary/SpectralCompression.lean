import Vtlean.Finitary.CayleyEffectiveRank

/-!
# Spectral threshold projections and retained energy

All diagonalization takes place in a finite subspace of the actual Hilbert
space. The resolvent and the resulting orthogonal projection act on the full
space. No spectral-gap or projection-movement estimate is assumed here.
-/

namespace Vtlean.Finitary

open InnerProductSpace MeasureTheory
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The actual resolvent acts reciprocally on each eigenvector. -/
theorem positiveResolvent_eigenvector (A : E →L[ℝ] E) (hA : A.IsPositive)
    {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) (v : E) (hv : A v = μ • v) :
    positiveResolvent A θ v = (μ + θ)⁻¹ • v := by
  have hp : 0 < μ + θ := by positivity
  have h := positiveResolvent_apply_regularized A hA hθ ((μ + θ)⁻¹ • v)
  have he : (A + θ • (1 : E →L[ℝ] E)) ((μ + θ)⁻¹ • v) = v := by
    rw [map_smul]
    have he' : (A + θ • (1 : E →L[ℝ] E)) v = (μ + θ) • v := by
      simp only [add_apply, smul_apply, one_apply_eq_self, hv, add_smul]
    rw [he', smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  rwa [he] at h

omit [CompleteSpace E] in
/-- A diagonal quadratic form on a finite containing subspace. -/
theorem inner_diagonal_on_subspace {ι : Type*} [Fintype ι]
    (W : Submodule ℝ E) (b : OrthonormalBasis ι ℝ W)
    (L : E →L[ℝ] E) (hL : L.IsSymmetric) (μ : ι → ℝ)
    (he : ∀ j, L (b j) = μ j • (b j : E)) (x : W) :
    ⟪L x, (x : E)⟫_ℝ = ∑ j, μ j * ⟪(b j : E), (x : E)⟫_ℝ ^ 2 := by
  have hx : (x : E) = ∑ j, ⟪(b j : E), (x : E)⟫_ℝ • (b j : E) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] using
      (congrArg (fun z : W => (z : E)) (b.sum_repr' x)).symm
  calc ⟪L x, (x : E)⟫_ℝ = ∑ j, ⟪(b j : E), (x : E)⟫_ℝ * ⟪L x, (b j : E)⟫_ℝ := by
        calc ⟪L x, (x : E)⟫_ℝ = ⟪L x, ∑ j, ⟪(b j : E), (x : E)⟫_ℝ • (b j : E)⟫_ℝ :=
            congrArg (fun z : E => ⟪L x, z⟫_ℝ) hx
          _ = _ := by simp only [inner_sum, real_inner_smul_right]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have hs : ⟪L x, (b j : E)⟫_ℝ = ⟪(x : E), L (b j)⟫_ℝ := hL x (b j)
      rw [hs, he, real_inner_smul_right, real_inner_comm (x : E) (b j : E)]
      ring

omit [CompleteSpace E] in
/-- The span of a finite orthonormal selection gives a genuine ambient projection. -/
theorem orthonormal_selection_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (hv : Orthonormal ℝ v) (T : Finset ι) :
    ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
      Module.finrank ℝ U = T.card ∧
      U.starProjection = ∑ j ∈ T, rankOne ℝ (v j) (v j) ∧
      ∀ j, U.starProjection (v j) = if j ∈ T then v j else 0 := by
  classical
  let U := Submodule.span ℝ (T.image v : Set E)
  have : FiniteDimensional ℝ U := Module.Finite.span_of_finite ℝ (T.image v).finite_toSet
  let b := OrthonormalBasis.span hv T
  have hdim : Module.finrank ℝ U = T.card := by
    rw [Module.finrank_eq_card_basis b.toBasis]
    simp
  have hproj : U.starProjection = ∑ j ∈ T, rankOne ℝ (v j) (v j) := by
    rw [b.starProjection_eq_sum_rankOne]
    simp only [b, OrthonormalBasis.span_apply]
    exact Finset.sum_coe_sort T (fun j => rankOne ℝ (v j) (v j))
  refine ⟨U, inferInstance, hdim, hproj, ?_⟩
  intro j
  rw [hproj]
  simp only [sum_apply, rankOne_apply, (orthonormal_iff_ite.mp hv)]
  by_cases hj : j ∈ T <;> simp [hj]

omit [CompleteSpace E] in
/-- A symmetric operator commutes with projection onto one of its eigenvectors. -/
theorem eigenvector_rankOne_commute (A : E →L[ℝ] E) (hA : A.IsSymmetric)
    (v : E) (μ : ℝ) (hv : A v = μ • v) :
    A * rankOne ℝ v v = rankOne ℝ v v * A := by
  ext x
  have hinner : ⟪v, A x⟫_ℝ = μ * ⟪v, x⟫_ℝ := by
    calc ⟪v, A x⟫_ℝ = ⟪A v, x⟫_ℝ := (hA v x).symm
      _ = _ := by rw [hv, real_inner_smul_left]
  simp only [mul_apply_eq_comp, rankOne_apply, map_smul, hv, hinner, smul_smul]
  rw [mul_comm]

/-- Threshold compression with its action on the chosen eigenbasis retained.
This data makes subsequent gap and movement estimates refer to the same projection. -/
theorem exists_spectral_threshold_projection_of_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : E →L[ℝ] E) (hA : A.IsPositive)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (hAW : LinearMap.range A.toLinearMap ≤ W) (b : OrthonormalBasis ι ℝ W)
    (μ : ι → ℝ) (hEigen : ∀ j, A (b j) = μ j • (b j : E)) (hμ : ∀ j, 0 ≤ μ j)
    {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) :
    ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
      U ≤ W ∧ A * U.starProjection = U.starProjection * A ∧
      (Module.finrank ℝ U : ℝ) ≤ finiteRankTrace A / t ∧
      (∀ j, U.starProjection (b j : E) = if t ≤ μ j then (b j : E) else 0) ∧
      ∀ x : W, ⟪(1 - U.starProjection) x, (x : E)⟫_ℝ ≤
        (t + θ) * ⟪positiveResolvent A θ x, (x : E)⟫_ℝ := by
  classical
  let v : ι → E := fun j => b j
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp b.orthonormal
  have he (j) : A (v j) = μ j • v j := hEigen j
  let T := Finset.univ.filter (fun j => t ≤ μ j)
  obtain ⟨U, hU, hdim, hproj, hQ⟩ := orthonormal_selection_projection v hv T
  have hUW : U ≤ W := by
    intro x hx
    have hfix : U.starProjection x = x := U.starProjection_eq_self_iff.mpr hx
    rw [← hfix, hproj]
    simp only [sum_apply, rankOne_apply]
    exact Submodule.sum_mem W (fun j _ => W.smul_mem _ (b j).property)
  have htrace : finiteRankTrace A = ∑ j, μ j := by
    rw [finiteRankTrace_eq_sum_inner A W hAW b]
    change (∑ j, ⟪A (v j), v j⟫_ℝ) = _
    simp_rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hv.1, one_pow, mul_one]
  have hcard : (T.card : ℝ) * t ≤ finiteRankTrace A := by
    rw [htrace]
    calc (T.card : ℝ) * t = ∑ _j ∈ T, t := by simp
      _ ≤ ∑ j ∈ T, μ j := Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
      _ ≤ ∑ j, μ j := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ T) (fun j _ _ => hμ j)
  have hcomm : A * U.starProjection = U.starProjection * A := by
    rw [hproj, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => eigenvector_rankOne_commute A hA.isSymmetric (v j) (μ j) (he j))
  refine ⟨U, hU, hUW, hcomm, ?_, ?_, ?_⟩
  · rw [hdim, le_div_iff₀ ht]
    exact hcard
  · intro j
    simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hQ j
  · intro x
    have hQc (j) : (1 - U.starProjection) (b j : E) =
        (if j ∈ T then (0 : ℝ) else 1) • (b j : E) := by
      change (v j - U.starProjection (v j)) = _
      rw [hQ]
      split_ifs <;> simp [v]
    have hR (j) : positiveResolvent A θ (b j) = (μ j + θ)⁻¹ • (b j : E) :=
      positiveResolvent_eigenvector A hA hθ (hμ j) (v j) (he j)
    rw [inner_diagonal_on_subspace W b (1 - U.starProjection)
      (by
        intro y z
        change ⟪y - U.starProjection y, z⟫_ℝ = ⟪y, z - U.starProjection z⟫_ℝ
        rw [inner_sub_left, inner_sub_right, U.inner_starProjection_left_eq_right]) _ hQc x,
      inner_diagonal_on_subspace W b (positiveResolvent A θ)
        (positiveResolvent_positive A hA hθ).isSymmetric _ hR x, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hden : 0 < μ j + θ := add_pos_of_nonneg_of_pos (hμ j) hθ
    have hs : (if j ∈ T then (0 : ℝ) else 1) ≤ (t + θ) * (μ j + θ)⁻¹ := by
      by_cases hj : j ∈ T
      · simp only [ite_eq_left hj]
        positivity
      · simp only [ite_eq_right hj]
        have hj' : μ j < t := lt_of_not_ge (by simpa only [T, Finset.mem_filter,
          Finset.mem_univ, true_and] using hj)
        rw [← div_eq_mul_inv, le_div_iff₀ hden]
        linarith
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hs (sq_nonneg ⟪(b j : E), (x : E)⟫_ℝ)

/-- A positive threshold selects a finite orthogonal projection with controlled
rank and a resolvent domination on the finite containing space. -/
theorem exists_spectral_threshold_projection (A : E →L[ℝ] E) (hA : A.IsPositive)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (hAW : LinearMap.range A.toLinearMap ≤ W) {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) :
    ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
      U ≤ W ∧ A * U.starProjection = U.starProjection * A ∧
      (Module.finrank ℝ U : ℝ) ≤ finiteRankTrace A / t ∧
      ∀ x : W, ⟪(1 - U.starProjection) x, (x : E)⟫_ℝ ≤
        (t + θ) * ⟪positiveResolvent A θ x, (x : E)⟫_ℝ := by
  let L := operatorOnSubspace A W hAW
  have hp : L.IsPositive := operatorOnSubspace_positive A hA W hAW
  let b := hp.isSymmetric.eigenvectorBasis rfl
  let μ := hp.isSymmetric.eigenvalues rfl
  have he (j) : A (b j) = μ j • (b j : E) :=
    congrArg (fun x : W => (x : E)) (hp.isSymmetric.apply_eigenvectorBasis rfl j)
  obtain ⟨U, hU, hUW, hcomm, hdim, _, hdom⟩ :=
    exists_spectral_threshold_projection_of_basis A hA W hAW b μ he
      (hp.nonneg_eigenvalues rfl) ht hθ
  exact ⟨U, hU, hUW, hcomm, hdim, hdom⟩

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- An actual finite-support energy second moment loses at most the threshold
plus regularization times its resolvent trace. The containing space is constructed. -/
theorem exists_secondMoment_spectral_compression (A : E →L[ℝ] E) (hA : A.IsPositive)
    (hfinite : FiniteDimensional ℝ (LinearMap.range A.toLinearMap))
    (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) :
    ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
      A * U.starProjection = U.starProjection * A ∧
      (Module.finrank ℝ U : ℝ) ≤ finiteRankTrace A / t ∧
      finiteRankTrace ((1 - U.starProjection) * pmfSecondMoment p f) ≤
        (t + θ) * finiteRankTrace (positiveResolvent A θ * pmfSecondMoment p f) := by
  classical
  let V := Submodule.span ℝ (f '' p.support)
  have : FiniteDimensional ℝ V := Module.Finite.span_of_finite ℝ (hp.image f)
  let W := LinearMap.range A.toLinearMap ⊔ V
  have hAW : LinearMap.range A.toLinearMap ≤ W := le_sup_left
  have hfW (x : Ω) (hx : x ∈ p.support) : f x ∈ W :=
    (show V ≤ W from le_sup_right) (Submodule.subset_span ⟨x, hx, rfl⟩)
  obtain ⟨U, hU, _, hcomm, hdim, hdom⟩ := exists_spectral_threshold_projection A hA W hAW ht hθ
  refine ⟨U, hU, hcomm, hdim, ?_⟩
  rw [finiteRankTrace_mul_secondMoment_general _ p hp,
    finiteRankTrace_mul_secondMoment_general _ p hp,
    ← integral_const_mul]
  rw [PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp),
    PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp)]
  apply Finset.sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (ENNReal.toReal_nonneg)
  simpa only [real_inner_comm] using hdom ⟨f x, hfW x (hp.mem_toFinset.mp hx)⟩

/-- The dimension and mass estimates hold for every threshold in the manuscript
window, allowing a later choice with a spectral gap. -/
theorem exists_secondMoment_compression_mass_at_threshold
    (A : E →L[ℝ] E) (hA : A.IsPositive)
    (hfinite : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) (htrace : finiteRankTrace A = 1)
    (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E)
    {t θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hsmall : θ * η ≤ 1 / 1000)
    (htlo : 1 / (1000 * η) ≤ t) (hthi : t ≤ 2 / (1000 * η))
    (hrank : finiteRankTrace (positiveResolvent A θ * pmfSecondMoment p f) ≤ 14 * η) :
    ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
      A * U.starProjection = U.starProjection * A ∧
      (Module.finrank ℝ U : ℝ) ≤ 1000 * η ∧
      finiteRankTrace ((1 - U.starProjection) * pmfSecondMoment p f) ≤ 1 / 10 := by
  have hη' : 0 < 1000 * η := by positivity
  have ht : 0 < t := lt_of_lt_of_le (by positivity) htlo
  have hlo := (div_le_iff₀ hη').mp htlo
  have hhi := (le_div_iff₀ hη').mp hthi
  obtain ⟨U, hU, hcomm, hdim, hmass⟩ := exists_secondMoment_spectral_compression A hA hfinite p hp f ht hθ
  refine ⟨U, hU, hcomm, ?_, ?_⟩
  · apply hdim.trans
    rw [htrace, div_le_iff₀ ht]
    nlinarith
  · have hb := mul_le_mul_of_nonneg_left hrank (show 0 ≤ t + θ by positivity)
    have hc : (t + θ) * (14 * η) ≤ (1 / 10 : ℝ) := by nlinarith
    exact hmass.trans (hb.trans hc)

/-- The first two compression bounds with the manuscript constants. Projection
movement is a separate spectral-gap estimate and is not part of this theorem. -/
theorem exists_secondMoment_compression_mass (A : E →L[ℝ] E) (hA : A.IsPositive)
    (hfinite : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) (htrace : finiteRankTrace A = 1)
    (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E)
    {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hsmall : θ * η ≤ 1 / 1000)
    (hrank : finiteRankTrace (positiveResolvent A θ * pmfSecondMoment p f) ≤ 14 * η) :
    ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
      A * U.starProjection = U.starProjection * A ∧
      (Module.finrank ℝ U : ℝ) ≤ 1000 * η ∧
      finiteRankTrace ((1 - U.starProjection) * pmfSecondMoment p f) ≤ 1 / 10 := by
  exact exists_secondMoment_compression_mass_at_threshold A hA hfinite htrace p hp f hθ hη hsmall
    (t := 1 / (1000 * η)) le_rfl (div_le_div_of_nonneg_right (by norm_num) (by positivity)) hrank

end Vtlean.Finitary
