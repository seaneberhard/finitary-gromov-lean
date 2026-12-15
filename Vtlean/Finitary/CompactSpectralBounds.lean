import Vtlean.Finitary.CompactSpectralSubspace

/-! # Quadratic bounds on both sides of the compact spectral cutoff -/

namespace Vtlean.Finitary

open InnerProductSpace Module.End
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem compactHighSpace_orthogonal_invariant (A : E →L[ℝ] E) (hA : A.IsSymmetric)
    (a : ℝ) : ∀ v ∈ (compactHighSpace A a)ᗮ, A v ∈ (compactHighSpace A a)ᗮ := by
  intro v hv w hw
  have hs : ⟪w, A v⟫_ℝ = ⟪A w, v⟫_ℝ := (hA w v).symm
  rw [hs]
  exact hv _ (compactHighSpace_invariant A a w hw)

/-- A larger norm on the complement would give a high eigenvector there. -/
theorem compactHighSpace_orthogonal_quadratic_upper (A : E →L[ℝ] E) (hA : A.IsPositive)
    (hc : IsCompactOperator A) {a : ℝ} (ha : 0 ≤ a)
    [FiniteDimensional ℝ (compactHighSpace A a)] (v : (compactHighSpace A a)ᗮ) :
    ⟪A v, (v : E)⟫_ℝ ≤ a * ‖(v : E)‖ ^ 2 := by
  let U := compactHighSpace A a
  let L : Uᗮ →L[ℝ] Uᗮ := A.restrict (compactHighSpace_orthogonal_invariant A hA.isSymmetric a)
  have hL : L.IsPositive := ⟨hA.isSymmetric.restrict_invariant
    (compactHighSpace_orthogonal_invariant A hA.isSymmetric a), fun x => hA.2 x⟩
  have hcL : IsCompactOperator L := hc.restrict'
    (compactHighSpace_orthogonal_invariant A hA.isSymmetric a)
  have hnorm : ‖L‖ ≤ a := by
    by_contra h
    have hlt : a < ‖L‖ := lt_of_not_ge h
    obtain ⟨w, hn, he⟩ := exists_unit_eigenvector L
      (positive_compact_hasEigenvalue_norm L hL hcL (ha.trans_lt hlt))
    have he' : A w = ‖L‖ • (w : E) := congrArg (fun x : Uᗮ => (x : E)) he
    have hQ := compactHighSpace_projection_eigenvector A hA.isSymmetric a w he'
    rw [ite_eq_left hlt.le, U.starProjection_apply_eq_zero_iff.mpr w.property] at hQ
    have hz : ‖w‖ = 0 := by simpa only [Submodule.norm_coe, norm_zero] using congrArg norm hQ.symm
    linarith
  change ⟪L v, v⟫_ℝ ≤ a * ‖v‖ ^ 2
  calc
    ⟪L v, v⟫_ℝ ≤ ‖L v‖ * ‖v‖ := real_inner_le_norm _ _
    _ ≤ (‖L‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg v)
    _ = ‖L‖ * ‖v‖ ^ 2 := by ring
    _ ≤ a * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)

omit [CompleteSpace E] in
/-- The quadratic form splits over an invariant finite-dimensional subspace. -/
theorem invariant_projection_quadratic_split (A : E →L[ℝ] E) (hA : A.IsSymmetric)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (hinv : ∀ v ∈ U, A v ∈ U) (x : E) :
    ⟪A x, x⟫_ℝ = ⟪A (U.starProjection x), U.starProjection x⟫_ℝ +
      ⟪A (x - U.starProjection x), x - U.starProjection x⟫_ℝ := by
  have hcross : ⟪A (U.starProjection x), x - U.starProjection x⟫_ℝ = 0 :=
    U.inner_right_of_mem_orthogonal (hinv _ (U.starProjection_apply_mem x))
      (U.sub_starProjection_mem_orthogonal x)
  have hcross' : ⟪A (x - U.starProjection x), U.starProjection x⟫_ℝ = 0 := by
    have hs : ⟪A (x - U.starProjection x), U.starProjection x⟫_ℝ =
        ⟪x - U.starProjection x, A (U.starProjection x)⟫_ℝ := hA _ _
    rw [hs, real_inner_comm]
    exact hcross
  calc
    ⟪A x, x⟫_ℝ = ⟪A (U.starProjection x) + A (x - U.starProjection x),
        U.starProjection x + (x - U.starProjection x)⟫_ℝ := by
      simp only [map_sub, add_sub_cancel]
    _ = _ := by simp only [inner_add_left, inner_add_right, hcross, hcross', add_zero, zero_add]

/-- The positive part above the cutoff, represented by a finite-rank operator. -/
noncomputable def spectralExcess (A : E →L[ℝ] E) (a : ℝ)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] : E →L[ℝ] E :=
  U.starProjection * (A - a • (1 : E →L[ℝ] E)) * U.starProjection

omit [CompleteSpace E] in
theorem spectralExcess_inner (A : E →L[ℝ] E) (a : ℝ)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (x y : E) :
    ⟪spectralExcess A a U x, y⟫_ℝ =
      ⟪A (U.starProjection x), U.starProjection y⟫_ℝ -
        a * ⟪U.starProjection x, U.starProjection y⟫_ℝ := by
  simp only [spectralExcess, mul_apply_eq_comp, U.inner_starProjection_left_eq_right,
    sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left]

omit [CompleteSpace E] in
theorem spectralExcess_range_le (A : E →L[ℝ] E) (a : ℝ)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] :
    LinearMap.range (spectralExcess A a U).toLinearMap ≤ U := by
  rintro _ ⟨x, rfl⟩
  exact U.starProjection_apply_mem _

omit [CompleteSpace E] in
theorem spectralExcess_positive (A : E →L[ℝ] E) (hA : A.IsSymmetric) (a : ℝ)
    [FiniteDimensional ℝ (compactHighSpace A a)] :
    (spectralExcess A a (compactHighSpace A a)).IsPositive := by
  let U := compactHighSpace A a
  constructor
  · intro x y
    change ⟪spectralExcess A a U x, y⟫_ℝ = ⟪x, spectralExcess A a U y⟫_ℝ
    rw [← real_inner_comm x (spectralExcess A a U y), spectralExcess_inner, spectralExcess_inner]
    have hs : ⟪A (U.starProjection x), U.starProjection y⟫_ℝ =
        ⟪U.starProjection x, A (U.starProjection y)⟫_ℝ := hA _ _
    rw [hs, real_inner_comm (U.starProjection x) (A (U.starProjection y)),
      real_inner_comm (U.starProjection x) (U.starProjection y)]
  · intro x
    change 0 ≤ ⟪spectralExcess A a U x, x⟫_ℝ
    rw [spectralExcess_inner, real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (compactHighSpace_quadratic_lower A hA a
      ⟨U.starProjection x, U.starProjection_apply_mem x⟩)

/-- The remainder after subtracting the excess is bounded above by the cutoff. -/
theorem spectralExcess_quadratic_upper (A : E →L[ℝ] E) (hA : A.IsPositive)
    (hc : IsCompactOperator A) {a : ℝ} (ha : 0 ≤ a)
    [FiniteDimensional ℝ (compactHighSpace A a)] (x : E) :
    ⟪A x, x⟫_ℝ ≤ a * ‖x‖ ^ 2 + ⟪spectralExcess A a (compactHighSpace A a) x, x⟫_ℝ := by
  let U := compactHighSpace A a
  have hlo := compactHighSpace_orthogonal_quadratic_upper A hA hc ha
    ⟨x - U.starProjection x, U.sub_starProjection_mem_orthogonal x⟩
  have hsplit := invariant_projection_quadratic_split A hA.isSymmetric U
    (compactHighSpace_invariant A a) x
  have hnorm : ‖x‖ ^ 2 = ‖U.starProjection x‖ ^ 2 + ‖x - U.starProjection x‖ ^ 2 := by
    simpa only [Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply] using
      U.norm_sq_eq_add_norm_sq_starProjection x
  rw [spectralExcess_inner, real_inner_self_eq_norm_sq]
  change ⟪A (x - U.starProjection x), x - U.starProjection x⟫_ℝ ≤
    a * ‖x - U.starProjection x‖ ^ 2 at hlo
  nlinarith

omit [CompleteSpace E] in
/-- The excess trace is the top compression trace minus the cutoff times rank. -/
theorem spectralExcess_trace (A : E →L[ℝ] E) (a : ℝ)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] :
    finiteRankTrace (spectralExcess A a U) =
      projectionTrace U A - a * (Module.finrank ℝ U : ℝ) := by
  rw [← projectionTrace_eq_finiteRankTrace_of_range_le U _ (spectralExcess_range_le A a U)]
  simp only [projectionTrace, coordinateEnergyCLM_apply, coordinateEnergy]
  simp only [spectralExcess_inner, U.starProjection_mem_subspace_eq_self,
    real_inner_self_eq_norm_sq, Submodule.norm_coe, (stdOrthonormalBasis ℝ U).norm_eq_one,
    one_pow, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm]

end Vtlean.Finitary
