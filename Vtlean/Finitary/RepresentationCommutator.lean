import Vtlean.Finitary.BoxContraction
import Vtlean.Finitary.OrthogonalCommutator
import Vtlean.Finitary.MilnorDerived

/-! # Commutator contraction on actual word balls

These statements use mathlib's commutator `a * b * a⁻¹ * b⁻¹` and left
conjugation, matching the existing derived-subgroup and normal-closure APIs.
-/

open scoped commutatorElement

namespace Vtlean.Finitary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : Type*} [Group G] [DecidableEq G]

/-- The quadratic operator estimate with the actual word-length leakage budgets. -/
theorem representation_commutator_wordBall_le (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    {a b g : G} {La Lb Lg : ℕ}
    (ha : a ∈ wordBall S La) (hb : b ∈ wordBall S Lb) (hg : g ∈ wordBall S Lg) :
    representationDisplacement ρ U (g * ⁅a, b⁆ * g⁻¹) ≤
      2 * representationDisplacement ρ U a * representationDisplacement ρ U b +
      2 * ((La + Lb + Lg : ℕ) : ℝ) * δ := by
  have h := orthogonal_conjugated_commutator_displacement_le U (ρ a)⁻¹ (ρ b)⁻¹ (ρ g)⁻¹
  rw [orthogonal_inverse_displacement_norm, orthogonal_inverse_displacement_norm] at h
  have he : orthogonalOperator (ρ (g * ⁅a, b⁆ * g⁻¹)) =
      orthogonalOperator (((ρ g)⁻¹)⁻¹ *
        (((ρ a)⁻¹)⁻¹ * ((ρ b)⁻¹)⁻¹ * (ρ a)⁻¹ * (ρ b)⁻¹) * (ρ g)⁻¹) := by
    simp only [commutatorElement_def, map_mul, map_inv, inv_inv]
  have hla := representation_leakage_wordBall_le ρ U S hδ hleak (wordBall_inv_mem S hsym ha)
  have hlb := representation_leakage_wordBall_le ρ U S hδ hleak (wordBall_inv_mem S hsym hb)
  have hlg := representation_leakage_wordBall_le ρ U S hδ hleak (wordBall_inv_mem S hsym hg)
  change ‖projectionLeakage U (orthogonalOperator (ρ a⁻¹))‖ ≤ _ at hla
  change ‖projectionLeakage U (orthogonalOperator (ρ b⁻¹))‖ ≤ _ at hlb
  change ‖projectionLeakage U (orthogonalOperator (ρ g⁻¹))‖ ≤ _ at hlg
  rw [map_inv] at hla hlb hlg
  dsimp [representationDisplacement]
  rw [he]
  push_cast
  linarith

/-- Uniform displacement on the two commutator entries yields the squaring recurrence. -/
theorem representation_commutator_squaring_le (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {δ τ : ℝ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    {a b g : G} {La Lb Lg : ℕ}
    (ha : a ∈ wordBall S La) (hb : b ∈ wordBall S Lb) (hg : g ∈ wordBall S Lg)
    (haτ : representationDisplacement ρ U a ≤ τ) (hbτ : representationDisplacement ρ U b ≤ τ) :
    representationDisplacement ρ U (g * ⁅a, b⁆ * g⁻¹) ≤
      2 * τ ^ 2 + 2 * ((La + Lb + Lg : ℕ) : ℝ) * δ := by
  have h := representation_commutator_wordBall_le ρ U S hsym hδ hleak ha hb hg
  have hab : representationDisplacement ρ U a * representationDisplacement ρ U b ≤ τ * τ :=
    mul_le_mul haτ hbτ (norm_nonneg _) hτ
  nlinarith

end Vtlean.Finitary
