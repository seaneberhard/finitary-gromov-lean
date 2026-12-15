import Vtlean.Finitary.RegularRepresentation

/-!
# Square summability of filtered regular coefficients

Finite convolution commutes with the right Laplacian. Young's bound is proved
directly by expressing correlation with a finite cutoff as a sum of isometries.
-/

namespace Vtlean.Finitary

open scoped lp InnerProductSpace ENNReal ComplexConjugate Topology

variable {G : Type*} [Group G]

noncomputable def finiteCorrelation (T : Finset G) (z : G → ℂ) :
    ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ) :=
  ∑ y ∈ T, conj (z y) •
    (leftRegular y⁻¹).toContinuousLinearEquiv.toContinuousLinearMap

theorem finiteCorrelation_apply (T : Finset G) (z : G → ℂ) (f : ℓ²(G, ℂ)) (x : G) :
    finiteCorrelation T z f x = ⟪l2FinitePart T z, rightRegular x f⟫_ℂ := by
  classical
  simp only [finiteCorrelation, sum_apply, smul_apply]
  change (∑ y ∈ T, conj (z y) • leftRegular y⁻¹ f) x = _
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    leftRegular_apply, inv_inv, smul_eq_mul]
  simp [l2FinitePart, sum_inner, lp.inner_single_left, RCLike.inner_apply, mul_comm]

theorem finiteCorrelation_commute (S T : Finset G) (z : G → ℂ) :
    Commute (representationLaplacian (rightRegular (𝕜 := ℂ)) S) (finiteCorrelation T z) := by
  have hleft (y : G) : Commute
      ((leftRegular (𝕜 := ℂ) y).toContinuousLinearEquiv.toContinuousLinearMap)
      (representationLaplacian (rightRegular (𝕜 := ℂ)) S) := by
    apply (Commute.one_right _).sub_right
    apply Commute.smul_right
    apply Commute.sum_right
    intro s _
    ext f x
    simp [mul_assoc]
  exact (Commute.sum_left T _ _ (fun y _ => (hleft y⁻¹).smul_left (conj (z y)))).symm

theorem rightRegular_single [DecidableEq G] (x u : G) (a : ℂ) :
    rightRegular x (lp.single 2 u a) = lp.single 2 (u * x⁻¹) a := by
  classical
  ext y
  simp only [rightRegular_apply, lp.single_apply, Pi.single_apply]
  congr 1
  exact propext eq_mul_inv_iff_mul_eq.symm

/-- Young's `ℓ² * ℓ¹` estimate for finite correlation. -/
theorem finiteCorrelation_norm_le (T K : Finset G) (z a : G → ℂ) :
    ‖finiteCorrelation T z (l2FinitePart K a)‖ ≤
      (∑ u ∈ K, ‖a u‖) * ‖l2FinitePart T z‖ := by
  classical
  let w := l2FinitePart T z
  have heq : finiteCorrelation T z (l2FinitePart K a) =
      ∑ u ∈ K, a u • l2Reindex ((Equiv.inv G).trans (Equiv.mulLeft u)) (star w) := by
    ext x
    rw [finiteCorrelation_apply]
    change ⟪w, rightRegular x (∑ u ∈ K, lp.single 2 u (a u))⟫_ℂ = _
    simp only [map_sum, inner_sum, rightRegular_single, lp.inner_single_right,
      lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, l2Reindex_apply,
      Equiv.trans_apply, Equiv.inv_apply, lp.star_apply,
      RCLike.inner_apply, smul_eq_mul]
    rfl
  rw [heq]
  calc ‖∑ u ∈ K, a u • l2Reindex ((Equiv.inv G).trans (Equiv.mulLeft u)) (star w)‖
      ≤ ∑ u ∈ K, ‖a u • l2Reindex ((Equiv.inv G).trans (Equiv.mulLeft u)) (star w)‖ :=
        norm_sum_le _ _
    _ = (∑ u ∈ K, ‖a u‖) * ‖l2FinitePart T z‖ := by
      simp [norm_smul, ← Finset.sum_mul, w]

/-- The filtered convolution bound for finite source approximations. -/
theorem finiteCorrelation_lowPass_norm_le (S T K : Finset G)
    (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε)
    (z : ℓ²(G, ℂ)) (a : G → ℂ) :
    ‖finiteCorrelation T z
      (lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) S) ε (l2FinitePart K a))‖ ≤
      (∑ u ∈ K, ‖a u‖) * ‖z‖ := by
  calc _ ≤ ‖finiteCorrelation T z (l2FinitePart K a)‖ :=
      lowPassOp_commuting_norm_le _ _ hε
        (representationLaplacian_nonneg _ S hS hsym) (finiteCorrelation_commute S T z) _
    _ ≤ (∑ u ∈ K, ‖a u‖) * ‖l2FinitePart T z‖ := finiteCorrelation_norm_le T K z a
    _ ≤ (∑ u ∈ K, ‖a u‖) * ‖z‖ := mul_le_mul_of_nonneg_left
      (l2FinitePart_norm_le T z) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

/-- Density promotes the finite convolution bound to every source vector. -/
theorem filtered_coefficient_finite_sum_le (S K X : Finset G)
    (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε)
    (z : ℓ²(G, ℂ)) (a : G → ℂ) :
    let f := lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) S) ε (l2FinitePart K a)
    ∑ x ∈ X, ‖⟪z, rightRegular x f⟫_ℂ‖ ^ 2 ≤ ((∑ u ∈ K, ‖a u‖) * ‖z‖) ^ 2 := by
  classical
  intro f
  have ht : Filter.Tendsto (fun T : Finset G => l2FinitePart T z) Filter.atTop (𝓝 z) :=
    lp.hasSum_single (by norm_num) z
  have hlim : Filter.Tendsto
      (fun T : Finset G => ∑ x ∈ X, ‖⟪l2FinitePart T z, rightRegular x f⟫_ℂ‖ ^ 2)
      Filter.atTop (𝓝 (∑ x ∈ X, ‖⟪z, rightRegular x f⟫_ℂ‖ ^ 2)) := by
    apply tendsto_finsetSum
    intro x _
    exact (ht.inner tendsto_const_nhds).norm.pow 2
  apply le_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro T
  have hsum := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (finiteCorrelation T z f) X
  have hnorm := pow_le_pow_left₀ (norm_nonneg _)
    (finiteCorrelation_lowPass_norm_le S T K hS hsym hε z a) 2
  have hsum' : ∑ x ∈ X, ‖⟪l2FinitePart T z, rightRegular x f⟫_ℂ‖ ^ 2 ≤
      ‖finiteCorrelation T z f‖ ^ 2 := by
    simpa only [finiteCorrelation_apply, ENNReal.toReal_ofNat, Real.rpow_two] using hsum
  exact hsum'.trans hnorm

/-- The literal complex coefficient function lies in `ℓ²(G)`. -/
theorem filtered_coefficient_mem_l2 (S K : Finset G)
    (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε)
    (z : ℓ²(G, ℂ)) (a : G → ℂ) :
    Memℓp (fun x => ⟪z, rightRegular x
      (lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) S) ε (l2FinitePart K a))⟫_ℂ) 2 := by
  apply memℓp_gen' (C := ((∑ u ∈ K, ‖a u‖) * ‖z‖) ^ 2)
  intro X
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    filtered_coefficient_finite_sum_le S K X hS hsym hε z a

noncomputable local instance convolutionRealInner : InnerProductSpace ℝ ℓ²(G, ℂ) :=
  InnerProductSpace.rclikeToReal ℂ ℓ²(G, ℂ)

/-- Square summability persists on taking the real coefficients used by `H`. -/
theorem filtered_real_coefficient_mem_l2 (S K : Finset G)
    (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε)
    (z : ℓ²(G, ℂ)) (a : G → ℂ) :
    Memℓp (coefficientMap (realRepresentation (rightRegular (𝕜 := ℂ)))
      (lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) S) ε (l2FinitePart K a)) z) 2 := by
  apply (filtered_coefficient_mem_l2 S K hS hsym hε z a).mono'
  intro x
  change ‖(⟪z, rightRegular x
    (lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) S) ε (l2FinitePart K a))⟫_ℂ).re‖ ≤ _
  exact Complex.abs_re_le_norm _

/-- The concrete map into `ℓ²(G,ℝ)`, bounded by the cutoff's `ℓ¹` norm. -/
noncomputable def filteredRealCoefficientMap (S K : Finset G)
    (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε)
    (a : G → ℂ) : ℓ²(G, ℂ) →L[ℝ] ℓ²(G, ℝ) := by
  let f := lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) S) ε (l2FinitePart K a)
  let L : ℓ²(G, ℂ) →ₗ[ℝ] ℓ²(G, ℝ) :=
    { toFun z := ⟨coefficientMap (realRepresentation (rightRegular (𝕜 := ℂ))) f z,
        filtered_real_coefficient_mem_l2 S K hS hsym hε z a⟩
      map_add' z w := by ext x; exact congrFun (map_add (coefficientMap _ f) z w) x
      map_smul' c z := by ext x; exact congrFun (map_smul (coefficientMap _ f) c z) x }
  refine L.mkContinuous (∑ u ∈ K, ‖a u‖) (fun z => ?_)
  apply lp.norm_le_of_forall_sum_le (by norm_num)
    (mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg z))
  intro X
  have hb := filtered_coefficient_finite_sum_le S K X hS hsym hε z a
  have hre : ∑ x ∈ X, ‖L z x‖ ^ 2 ≤ ∑ x ∈ X, ‖⟪z, rightRegular x f⟫_ℂ‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro x _
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact Complex.abs_re_le_norm _
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hre.trans hb

@[simp] theorem filteredRealCoefficientMap_apply (S K : Finset G)
    (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε)
    (a : G → ℂ) (z : ℓ²(G, ℂ)) (x : G) :
    filteredRealCoefficientMap S K hS hsym hε a z x =
      coefficientMap (realRepresentation (rightRegular (𝕜 := ℂ)))
        (lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) S) ε (l2FinitePart K a)) z x := rfl

theorem filteredRealCoefficientMap_norm_le (S K : Finset G)
    (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε)
    (a : G → ℂ) : ‖filteredRealCoefficientMap S K hS hsym hε a‖ ≤ ∑ u ∈ K, ‖a u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro z
  apply lp.norm_le_of_forall_sum_le (by norm_num)
    (mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg z))
  intro X
  have hb := filtered_coefficient_finite_sum_le S K X hS hsym hε z a
  have hre : ∑ x ∈ X, ‖filteredRealCoefficientMap S K hS hsym hε a z x‖ ^ 2 ≤
      ∑ x ∈ X, ‖⟪z, rightRegular x
        (lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) S) ε (l2FinitePart K a))⟫_ℂ‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro x _
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact Complex.abs_re_le_norm _
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hre.trans hb

end Vtlean.Finitary
