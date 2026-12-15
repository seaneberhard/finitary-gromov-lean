import Vtlean.Finitary.GeometricTopPackage
import Vtlean.Finitary.SubgroupLocality

/-! # Uniform scalar evaluation bounds control projected displacement norms

Testing every unit vector avoids a square-root-of-dimension loss.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped InnerProductSpace commutatorElement

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coefficient differences equal the scalar tests of the literal projected
orbit difference, in the selected subspace's Hilbert structure. -/
theorem coefficient_difference_eq_projected_inner (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E)
    (V : Submodule ℝ E) [CompleteSpace V] (u : V) (x y : G) :
    coefficientMap ρ k (u : E) x - coefficientMap ρ k (u : E) y =
      ⟪u, V.orthogonalProjectionOnto (ρ x k - ρ y k)⟫_ℝ := by
  change ⟪(u : E), ρ x k⟫_ℝ - ⟪(u : E), ρ y k⟫_ℝ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_sub_right]

/-- A bound uniform over unit coefficient directions gives the same projected
norm bound, with no dimension factor. -/
theorem projected_orbit_difference_norm_le_of_unit_coefficients
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E) (V : Submodule ℝ E) [CompleteSpace V]
    (x y : G) {C : ℝ} (hC : 0 ≤ C)
    (hscalar : ∀ u : V, ‖(u : E)‖ = 1 →
      |coefficientMap ρ k (u : E) x - coefficientMap ρ k (u : E) y| ≤ C) :
    ‖V.orthogonalProjectionOnto (ρ x k - ρ y k)‖ ≤ C := by
  let z := V.orthogonalProjectionOnto (ρ x k - ρ y k)
  by_cases hz : z = 0
  · change ‖z‖ ≤ C
    simpa only [hz, norm_zero] using hC
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : V := ‖z‖⁻¹ • z
    have hu : ‖(u : E)‖ = 1 := by
      change ‖u‖ = 1
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    have h := hscalar u hu
    rw [coefficient_difference_eq_projected_inner] at h
    change |⟪u, z⟫_ℝ| ≤ C at h
    simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    have heq : ‖z‖⁻¹ * ‖z‖ ^ 2 = ‖z‖ := by field_simp
    rw [heq, abs_of_nonneg (norm_nonneg z)] at h
    exact h

/-- The observable used in packing has the same bound after subtracting the
evaluation seed at the identity. -/
theorem projected_displacement_difference_norm_le_of_unit_coefficients
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E) (V : Submodule ℝ E) [CompleteSpace V]
    (x y : G) {C : ℝ} (hC : 0 ≤ C)
    (hscalar : ∀ u : V, ‖(u : E)‖ = 1 →
      |coefficientMap ρ k (u : E) x - coefficientMap ρ k (u : E) y| ≤ C) :
    ‖V.orthogonalProjectionOnto (ρ x k - k) - V.orthogonalProjectionOnto (ρ y k - k)‖ ≤ C := by
  rw [← map_sub, sub_sub_sub_cancel_right]
  exact projected_orbit_difference_norm_le_of_unit_coefficients ρ k V x y hC hscalar

variable [DecidableEq G]

/-- The already proved scalar commutator locality gives actual vector locality
for the projected evaluation map, without a rank-dependent loss. -/
theorem projected_displacement_subgroup_locality
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E) (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (S T : Finset G) (hS : S.Nonempty) (hsymS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hsymT : ∀ t ∈ T, t⁻¹ ∈ T)
    (hgradient : ∀ (v : E) (x : G), (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      (coefficientMap ρ k v (x * s) - coefficientMap ρ k v x) ^ 2 ≤ ‖v‖ ^ 2)
    {q N r M : ℕ} (hT : T ⊆ wordBall S q) (hroom : q * N + r ≤ M) (hqM : q ≤ M)
    {δ τ : ℝ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hqδ : (q : ℝ) * δ ≤ τ)
    (hleak : ∀ s ∈ S, ‖projectionLeakage V (orthogonalOperator (ρ s))‖ ≤ δ)
    (hwitness : ∀ t ∈ T, ∃ a ∈ wordBall S q, ∃ b ∈ wordBall S q, ∃ g ∈ wordBall S q,
      t = g * ⁅a, b⁆ * g⁻¹ ∧ representationDisplacement ρ V a ≤ τ ∧ representationDisplacement ρ V b ≤ τ)
    {h y : G} (hh : h ∈ wordBall T N) (hy : y ∈ wordBall S r) :
    ‖V.orthogonalProjectionOnto (ρ (h * y) k - k) - V.orthogonalProjectionOnto (ρ y k - k)‖ ≤
      54 * (N : ℝ) * (M : ℝ) * Real.sqrt S.card * τ := by
  apply projected_displacement_difference_norm_le_of_unit_coefficients ρ k V (h * y) y (by positivity)
  intro u hu
  exact coefficient_subgroup_locality ρ k V S T hS hsymS hsymT hgradient
    hT hroom hqM hδ hτ hqδ hleak hwitness u hu hh hy

end Vtlean.Finitary
