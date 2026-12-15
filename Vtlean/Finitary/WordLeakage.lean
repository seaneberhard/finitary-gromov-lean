import Vtlean.Finitary.WalkCompression

/-! # Leakage propagation along actual word balls -/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped InnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem orthogonal_operator_norm_le_one (T : E ≃ₗᵢ[ℝ] E) :
    ‖T.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp

omit [CompleteSpace E] in
/-- Compression leakage is subadditive for products of contractions. -/
theorem projectionLeakage_mul_norm_le (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (A B : E →L[ℝ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖projectionLeakage U (A * B)‖ ≤ ‖projectionLeakage U A‖ + ‖projectionLeakage U B‖ := by
  have hQ : ‖U.starProjection‖ ≤ 1 := U.starProjection_norm_le
  have hC : ‖(1 : E →L[ℝ] E) - U.starProjection‖ ≤ 1 := by
    rw [← U.starProjection_orthogonal']
    exact Uᗮ.starProjection_norm_le
  have hr (X Y : E →L[ℝ] E) (hY : ‖Y‖ ≤ 1) : ‖X * Y‖ ≤ ‖X‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg X) hY)
  have hl (X Y : E →L[ℝ] E) (hX : ‖X‖ ≤ 1) : ‖X * Y‖ ≤ ‖Y‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg Y) hX)
  have he : projectionLeakage U (A * B) = projectionLeakage U A * B * U.starProjection +
      (1 - U.starProjection) * A * projectionLeakage U B := by
    simp only [projectionLeakage]
    noncomm_ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((hr _ _ hQ).trans (hr _ _ hB))
    (by rw [mul_assoc]; exact (hl _ _ hC).trans (hl _ _ hA)))

omit [CompleteSpace E] in
@[simp] theorem projectionLeakage_one (U : Submodule ℝ E) [FiniteDimensional ℝ U] :
    projectionLeakage U (1 : E →L[ℝ] E) = 0 := by
  rw [projectionLeakage, mul_one, sub_mul, one_mul, U.isIdempotentElem_starProjection.eq, sub_self]

/-- Projection displacement is controlled by forward and inverse leakage. -/
theorem projection_conjugation_norm_le (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (T : E ≃ₗᵢ[ℝ] E) :
    ‖operatorConjugation T.symm U.starProjection - U.starProjection‖ ≤
      ‖projectionLeakage U T.toContinuousLinearEquiv.toContinuousLinearMap‖ +
      ‖projectionLeakage U T.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ := by
  let C := T.toContinuousLinearEquiv.toContinuousLinearMap
  let B := T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Q := U.starProjection
  have hQ : star Q = Q := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact U.starProjection_isSymmetric.clm_adjoint_eq
  have hB : star B = C := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact T.symm.adjoint_eq_symm
  have hAdj : (projectionLeakage U B).adjoint = Q * C * (1 - Q) := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    simp only [projectionLeakage, star_mul, star_sub, star_one]
    rw [hQ, hB]
    change Q * (C * (1 - Q)) = _
    rw [mul_assoc]
  have hBC : B * C = 1 := by ext x; simp [B, C, mul_apply_eq_comp]
  have hD : operatorConjugation T.symm Q - Q =
      B * ((projectionLeakage U B).adjoint - projectionLeakage U C) := by
    rw [hAdj]
    have hconj : operatorConjugation T.symm Q = B * Q * C := by
      ext x
      simp [B, C, mul_apply_eq_comp]
    rw [hconj, projectionLeakage]
    change B * Q * C - Q = B * (Q * C * (1 - Q) - (1 - Q) * C * Q)
    have halg : B * (Q * C * (1 - Q) - (1 - Q) * C * Q) = B * Q * C - (B * C) * Q := by
      noncomm_ring
    rw [halg, hBC, one_mul]
  change ‖operatorConjugation T.symm Q - Q‖ ≤ _
  rw [hD]
  calc ‖B * ((projectionLeakage U B).adjoint - projectionLeakage U C)‖
      ≤ ‖(projectionLeakage U B).adjoint - projectionLeakage U C‖ :=
        (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (orthogonal_operator_norm_le_one T.symm))
    _ ≤ ‖(projectionLeakage U B).adjoint‖ + ‖projectionLeakage U C‖ := norm_sub_le _ _
    _ = _ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring

variable {G : Type*} [Group G]

omit [CompleteSpace E] in
theorem representation_leakage_mul_le (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (g h : G) :
    ‖projectionLeakage U (ρ (g * h)).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
      ‖projectionLeakage U (ρ g).toContinuousLinearEquiv.toContinuousLinearMap‖ +
      ‖projectionLeakage U (ρ h).toContinuousLinearEquiv.toContinuousLinearMap‖ := by
  have he : (ρ (g * h)).toContinuousLinearEquiv.toContinuousLinearMap =
      (ρ g).toContinuousLinearEquiv.toContinuousLinearMap *
        (ρ h).toContinuousLinearEquiv.toContinuousLinearMap := by ext x; simp [map_mul]
  rw [he]
  exact projectionLeakage_mul_norm_le U _ _ (orthogonal_operator_norm_le_one _) (orthogonal_operator_norm_le_one _)

variable [DecidableEq G]

omit [CompleteSpace E] in
/-- Scalar subadditivity propagates generator bounds through the actual finite balls. -/
theorem subadditive_wordBall_bound (f : G → ℝ) (h1 : f 1 = 0)
    (hmul : ∀ g h, f (g * h) ≤ f g + f h) (S : Finset G) {δ : ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ s ∈ S, f s ≤ δ) {n : ℕ} {g : G} (hg : g ∈ wordBall S n) :
    f g ≤ (n : ℝ) * δ := by
  induction n generalizing g with
  | zero =>
      have hg' : g = 1 := by simpa using hg
      subst g
      simp [h1]
  | succ n ih =>
      obtain ⟨x, hx, s, hs, rfl⟩ := Finset.mem_mul.mp (show g ∈ wordBall S n * insert 1 S by
        simpa [wordBall, pow_succ] using hg)
      have hs' : f s ≤ δ := by
        rcases Finset.mem_insert.mp hs with rfl | hs
        · simpa [h1] using hδ
        · exact hS s hs
      have hh := hmul x s
      have hi := ih hx
      simp only [Nat.cast_add, Nat.cast_one]
      linarith

omit [CompleteSpace E] in
/-- The actual representation leakage is at most radius times generator leakage. -/
theorem representation_leakage_wordBall_le (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G) {δ : ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ s ∈ S, ‖projectionLeakage U (ρ s).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ δ)
    {n : ℕ} {g : G} (hg : g ∈ wordBall S n) :
    ‖projectionLeakage U (ρ g).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ (n : ℝ) * δ := by
  apply subadditive_wordBall_bound (fun x => ‖projectionLeakage U (ρ x).toContinuousLinearEquiv.toContinuousLinearMap‖)
    _ (representation_leakage_mul_le ρ U) S hδ hS hg
  simp only [map_one]
  change ‖projectionLeakage U (1 : E →L[ℝ] E)‖ = 0
  simp

omit [CompleteSpace E] in
/-- Actual word length controls representation leakage. -/
theorem representation_leakage_wordLength_le (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ s ∈ S, ‖projectionLeakage U (ρ s).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ δ)
    (g : G) : ‖projectionLeakage U (ρ g).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
      (wordLength S hsym hgen g : ℝ) * δ :=
  representation_leakage_wordBall_le ρ U S hδ hS (mem_wordBall_length S hsym hgen g)

/-- Projection displacement throughout a symmetric word ball. -/
theorem projection_conjugation_wordBall_le (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ s ∈ S, ‖projectionLeakage U (ρ s).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ δ)
    {n : ℕ} {g : G} (hg : g ∈ wordBall S n) :
    ‖operatorConjugation (ρ g).symm U.starProjection - U.starProjection‖ ≤ 2 * (n : ℝ) * δ := by
  have hf := representation_leakage_wordBall_le ρ U S hδ hS hg
  have hb := representation_leakage_wordBall_le ρ U S hδ hS (wordBall_inv_mem S hsym hg)
  rw [map_inv] at hb
  have h := projection_conjugation_norm_le U (ρ g)
  change ‖projectionLeakage U (ρ g).symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ _ at hb
  linarith

end Vtlean.Finitary
