import Vtlean.Finitary.CompressedDisplacement
import Vtlean.Finitary.FiniteCellNormal

/-! # Contracting normal generators from a cover of the compressed operators

All operators act on the actual finite-dimensional compressed space. The
cover, its cardinal bound, and the Milnor scale remain explicit inputs.
-/

namespace Vtlean.Finitary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : Type*} [Group G]

/-- Displacement on the fixed finite-dimensional space. -/
noncomputable def representationDisplacement (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (g : G) : ℝ :=
  ‖(orthogonalOperator (ρ g) - 1) * U.starProjection‖

/-- The concrete compressed action, taking values in the operator space on `U`. -/
noncomputable def representationCompression (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (g : G) : U →L[ℝ] U :=
  compressedOperator U (orthogonalOperator (ρ g))

theorem representationCompression_norm_le (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (g : G) :
    ‖representationCompression ρ U g‖ ≤ 1 :=
  (compressedOperator_norm_le U _).trans (orthogonal_operator_norm_le_one (ρ g))

@[simp] theorem representationDisplacement_inv (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (g : G) :
    representationDisplacement ρ U g⁻¹ = representationDisplacement ρ U g := by
  simpa only [representationDisplacement, map_inv] using orthogonal_inverse_displacement_norm U (ρ g)

/-- Same-cell compressed operators give a small quotient on the original Hilbert space. -/
theorem representationDisplacement_quotient_le (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (a b : G) :
    representationDisplacement ρ U (a⁻¹ * b) ≤
      dist (representationCompression ρ U a) (representationCompression ρ U b) +
        ‖projectionLeakage U (orthogonalOperator (ρ a))‖ +
        ‖projectionLeakage U (orthogonalOperator (ρ b))‖ := by
  simp only [representationDisplacement, map_mul, map_inv]
  rw [orthogonal_quotient_displacement_norm]
  have h := difference_projection_norm_le U (orthogonalOperator (ρ b)) (orthogonalOperator (ρ a))
  have hd := dist_eq_norm (representationCompression ρ U a) (representationCompression ρ U b)
  rw [hd]
  dsimp [representationCompression]
  have hn := norm_sub_rev (compressedOperator U (orthogonalOperator (ρ a)))
    (compressedOperator U (orthogonalOperator (ρ b)))
  linarith

/-- Left conjugation matches `boundedConjugates`; its cost uses inverse-conjugator leakage. -/
theorem representationDisplacement_conjugate_le (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (g t : G) :
    representationDisplacement ρ U (g * t * g⁻¹) ≤ representationDisplacement ρ U t +
      2 * ‖projectionLeakage U (orthogonalOperator (ρ g⁻¹))‖ := by
  simpa only [representationDisplacement, map_mul, map_inv, inv_inv] using
    orthogonal_conjugate_displacement_le U (ρ t) (ρ g)⁻¹

variable [DecidableEq G]

/-- A metric cover of the actual compressed action produces contracting normal generators.
The conclusion includes actual finite index, symmetry, length bounds, and the full
operator displacement estimate, with no assumed normality or contraction. -/
theorem exists_contracting_normal_generators_of_cover (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (C : Finset (U →L[ℝ] U)) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hcover : ∀ g : G, ∃ x ∈ C, dist (representationCompression ρ U g) x ≤ ε)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    {R m : ℕ} (hrad : m * (m + 2 * C.card + 2) ≤ R)
    (hvol : (wordBall S R).card < 2 ^ m) :
    ∃ V : Finset G, (∀ v ∈ V, v⁻¹ ∈ V) ∧
      V ⊆ wordBall S (2 * C.card + 1 + 2 * (m - 1)) ∧
      (Subgroup.closure (V : Set G)).Normal ∧
      (Subgroup.closure (V : Set G)).FiniteIndex ∧
      (Subgroup.closure (V : Set G)).index ≤ C.card ∧
      ∀ v ∈ V, representationDisplacement ρ U v ≤
        2 * ε + ((2 * C.card + 1 + 2 * (m - 1) : ℕ) : ℝ) * δ := by
  classical
  obtain ⟨i, hi, V, hsymV, hball, hnormal, hfinite, hindex, hwitness⟩ :=
    exists_short_normal_subgroup_of_metric_cover S (representationCompression ρ U) C
      hcover hsym hgen hrad hvol
  refine ⟨V, hsymV, hball, hnormal, hfinite, hindex, ?_⟩
  intro v hv
  obtain ⟨g, hg, a, ha, b, hb, hab, hform⟩ := hwitness v hv
  have hla := representation_leakage_wordBall_le ρ U S hδ hleak ha
  have hlb := representation_leakage_wordBall_le ρ U S hδ hleak hb
  have hlg := representation_leakage_wordBall_le ρ U S hδ hleak (wordBall_inv_mem S hsym hg)
  have hquot := representationDisplacement_quotient_le ρ U a b
  have hquot' : representationDisplacement ρ U (a⁻¹ * b) ≤ 2 * ε + ((2 * i + 1 : ℕ) : ℝ) * δ := by
    change ‖projectionLeakage U (orthogonalOperator (ρ a))‖ ≤ _ at hla
    change ‖projectionLeakage U (orthogonalOperator (ρ b))‖ ≤ _ at hlb
    push_cast at hlb ⊢
    linarith
  have hlen : ((2 * i + 1 : ℕ) : ℝ) * δ ≤ ((2 * C.card + 1 : ℕ) : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * i + 1 ≤ 2 * C.card + 1 by omega)) hδ
  change ‖projectionLeakage U (orthogonalOperator (ρ g⁻¹))‖ ≤ _ at hlg
  rcases hform with rfl | rfl
  · have hc := representationDisplacement_conjugate_le ρ U g (a⁻¹ * b)
    push_cast at hquot' hlen ⊢
    linarith
  · have hc := representationDisplacement_conjugate_le ρ U g (a⁻¹ * b)⁻¹
    rw [representationDisplacement_inv] at hc
    push_cast at hquot' hlen ⊢
    linarith

end Vtlean.Finitary
