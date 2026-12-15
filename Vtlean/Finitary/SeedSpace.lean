import Vtlean.Finitary.ContinuousSeed
import Vtlean.Finitary.CoefficientSpace

/-!
# From a low-Rayleigh test vector to an almost-harmonic function space

This module supplies the real/complex bridge and constructs the normalized seed
for a unitary representation and a finite symmetric averaging set. The existence
of the low-Rayleigh test vector is an explicit input; it is not postulated.
-/

namespace Vtlean.Finitary

open scoped InnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

/-- A unitary operator acts orthogonally on the underlying real Hilbert space. -/
noncomputable def realIsometry (U : E ≃ₗᵢ[ℂ] E) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ
  norm_map' := U.norm_map

noncomputable def realRepresentation (ρ : G →* E ≃ₗᵢ[ℂ] E) : G →* E ≃ₗᵢ[ℝ] E where
  toFun g := realIsometry (ρ g)
  map_one' := by ext x; simp [realIsometry]
  map_mul' g h := by ext x; change ρ (g * h) x = ρ g (ρ h x); rw [map_mul]; rfl

@[simp] theorem realRepresentation_apply (ρ : G →* E ≃ₗᵢ[ℂ] E) (g : G) (x : E) :
    realRepresentation ρ g x = ρ g x := rfl

/-- The averaging Laplacian, as a bounded complex-linear operator. -/
noncomputable def representationLaplacian (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G) : E →L[ℂ] E :=
  1 - (S.card : ℝ)⁻¹ • ∑ s ∈ S, (ρ s).toContinuousLinearEquiv.toContinuousLinearMap

theorem representationLaplacian_apply (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G) (x : E) :
    representationLaplacian ρ S x = seedLaplacian (realRepresentation ρ) S x := by
  simp [representationLaplacian, seedLaplacian]

theorem representationAverage_norm_le (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G)
    (hS : S.Nonempty) : ‖1 - representationLaplacian ρ S‖ ≤ 1 := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  have hnonneg : 0 ≤ (S.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have happ : (1 - representationLaplacian ρ S) x = (S.card : ℝ)⁻¹ • ∑ s ∈ S, ρ s x := by
    simp [representationLaplacian]
  rw [happ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg, one_mul]
  calc (S.card : ℝ)⁻¹ * ‖∑ s ∈ S, ρ s x‖
      ≤ (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hnonneg
    _ = ‖x‖ := by simp [hc]

/-- Symmetric averaging gives a positive self-adjoint Laplacian in any dimension. -/
theorem representationLaplacian_nonneg (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G)
    (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) : 0 ≤ representationLaplacian ρ S := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  constructor
  · intro u v
    have hpair : ∑ s ∈ S, ⟪ρ s u, v⟫_ℂ = ∑ s ∈ S, ⟪u, ρ s v⟫_ℂ := by
      apply Finset.sum_bij (fun s _ => s⁻¹)
      · exact hsym
      · intro a _ b _ hab; exact inv_injective hab
      · intro b hb; exact ⟨b⁻¹, hsym b hb, inv_inv b⟩
      · intro a _
        rw [LinearIsometryEquiv.inner_map_eq_flip, map_inv]
        rfl
    change ⟪representationLaplacian ρ S u, v⟫_ℂ = ⟪u, representationLaplacian ρ S v⟫_ℂ
    simp only [representationLaplacian_apply, seedLaplacian, realRepresentation_apply,
      inner_sub_left, inner_sub_right, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
      sum_inner, inner_sum, hpair]
  · intro x
    have hn : 0 ≤ (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖realRepresentation ρ s x - x‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S.card))
        (Finset.sum_nonneg (fun s _ => sq_nonneg _))
    have he := seed_energy_identity (realRepresentation ρ) S hS x
    rw [← representationLaplacian_apply, real_inner_eq_re_inner ℂ] at he
    change 0 ≤ (⟪representationLaplacian ρ S x, x⟫_ℂ).re
    change _ = 2 * (⟪representationLaplacian ρ S x, x⟫_ℂ).re at he
    linarith

variable [CompleteSpace E]

/-- The continuous-filter seed theorem for an actual group representation. Both
normalization and the Laplacian estimate are conclusions, not structure assumptions. -/
theorem exists_normalized_coefficient_seed (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G)
    (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε)
    (φ ψ : E)
    (hkernel : representationLaplacian ρ S φ = representationLaplacian ρ S ψ)
    (horth : ∀ z, representationLaplacian ρ S z = 0 → ⟪z, ψ⟫_ℂ = 0)
    (hRayleigh : (⟪representationLaplacian ρ S ψ, ψ⟫_ℂ).re < ε * ‖ψ‖ ^ 2) :
    ∃ c : ℝ, 0 < c ∧
      let f := lowPassOp (representationLaplacian ρ S) ε (c • φ)
      (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖realRepresentation ρ s f - f‖ ^ 2 = 1 ∧
      ‖seedLaplacian (realRepresentation ρ) S f‖ ^ 2 ≤ ε / 2 ∧
      ∀ (v : coefficientSpace (realRepresentation ρ) f) (x : G),
        (S.card : ℝ)⁻¹ * ∑ s ∈ S,
          (coefficientMap (realRepresentation ρ) f v (x * s) -
            coefficientMap (realRepresentation ρ) f v x) ^ 2 ≤ ‖v‖ ^ 2 ∧
        |coefficientMap (realRepresentation ρ) f v x - (S.card : ℝ)⁻¹ *
          ∑ s ∈ S, coefficientMap (realRepresentation ρ) f v (x * s)| ≤
            ‖v‖ * Real.sqrt (ε / 2) := by
  let A := representationLaplacian ρ S
  have hA : 0 ≤ A := representationLaplacian_nonneg ρ S hS hsym
  obtain ⟨c, hc, henergy, hlap, _⟩ := exists_normalized_lowPass_seed A hε hA φ ψ hkernel horth hRayleigh
  let f := lowPassOp A ε (c • φ)
  have hE : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖realRepresentation ρ s f - f‖ ^ 2 = 1 := by
    rw [seed_energy_identity _ _ hS, ← representationLaplacian_apply, real_inner_eq_re_inner ℂ]
    exact henergy
  have hL : ‖seedLaplacian (realRepresentation ρ) S f‖ ^ 2 ≤ ε / 2 := by
    rw [← representationLaplacian_apply]
    exact hlap
  have hL' : ‖seedLaplacian (realRepresentation ρ) S f‖ ≤ Real.sqrt (ε / 2) := by
    have hs := Real.sq_sqrt (show 0 ≤ ε / 2 by positivity)
    have hn := Real.sqrt_nonneg (ε / 2)
    nlinarith [norm_nonneg (seedLaplacian (realRepresentation ρ) S f)]
  refine ⟨c, hc, hE, hL, ?_⟩
  intro v x
  constructor
  · exact coefficient_gradient_bound _ S f v hE x
  · exact (coefficient_laplacian_bound _ S f v x).trans
      (mul_le_mul_of_nonneg_left hL' (norm_nonneg (v : E)))

/-- The manuscript's mean defect at time `n+1`, with a sharper bound. This
verifies the downstream use of the upper cutoff without assuming a lower cutoff. -/
theorem filtered_mean_defect_bound (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G)
    (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε) (x : E)
    (henergy : 2 * (⟪representationLaplacian ρ S (lowPassOp (representationLaplacian ρ S) ε x),
      lowPassOp (representationLaplacian ρ S) ε x⟫_ℂ).re = 1) (n : ℕ) :
    let A := representationLaplacian ρ S
    let f := lowPassOp A ε x
    let P := 1 - A
    let v := f - (P ^ n) f
    (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s v - v + (P ^ n) (-A f)‖ ^ 2 ≤
      2 * (n : ℝ) ^ 2 * ε ^ 2 + ε := by
  let A := representationLaplacian ρ S
  let f := lowPassOp A ε x
  let P := 1 - A
  let v := f - (P ^ n) f
  let z := (P ^ n) (-A f)
  have hA : 0 ≤ A := representationLaplacian_nonneg ρ S hS hsym
  have hP : ‖P‖ ≤ 1 := representationAverage_norm_le ρ S hS
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  have hnonneg : 0 ≤ (S.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hv : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 ≤ (n : ℝ) ^ 2 * ε ^ 2 := by
    change (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖realRepresentation ρ s v - v‖ ^ 2 ≤ _
    rw [seed_energy_identity _ _ hS, ← representationLaplacian_apply, real_inner_eq_re_inner ℂ]
    exact lowPassOp_displacement_energy A hε hA hP x henergy n
  have hAf : ‖A f‖ ^ 2 ≤ ε / 2 := by
    have h := lowPassOp_laplacian_le A hε hA x
    nlinarith [henergy]
  have hz : ‖z‖ ^ 2 ≤ ε / 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg z) (norm_pow_apply_le P hP (-A f) n) 2
    simp only [norm_neg] at h
    exact h.trans hAf
  have hterm (s : G) : ‖ρ s v - v + z‖ ^ 2 ≤ 2 * ‖ρ s v - v‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg (ρ s v - v + z)) (norm_add_le (ρ s v - v) z) 2
    nlinarith [sq_nonneg (‖ρ s v - v‖ - ‖z‖)]
  have hsum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun s (_ : s ∈ S) => hterm s)) hnonneg
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
  have heq : (S.card : ℝ)⁻¹ *
      (2 * ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 + 2 * ((S.card : ℝ) * ‖z‖ ^ 2)) =
      2 * ((S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s v - v‖ ^ 2) + 2 * ‖z‖ ^ 2 := by
    field_simp
  rw [heq] at hsum
  change (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s v - v + z‖ ^ 2 ≤ _
  linarith

end Vtlean.Finitary
