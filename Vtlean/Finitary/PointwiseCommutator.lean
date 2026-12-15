import Vtlean.Finitary.CoefficientLipschitz
import Vtlean.Finitary.RepresentationCommutator

/-! # Pointwise commutator differences from the gradient bound -/

open scoped commutatorElement

namespace Vtlean.Finitary

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expand a conjugated commutator into differences of two small vectors' coefficients.
The convention is mathlib's `[a,b]=aba⁻¹b⁻¹` and left conjugation. -/
theorem coefficient_commutator_identity (ρ : G →* E ≃ₗᵢ[ℝ] E) (k u : E) (a b g x : G) :
    let v := ρ g⁻¹ u
    let y := b⁻¹ * a⁻¹ * g⁻¹ * x
    coefficientMap ρ k u ((g * ⁅a, b⁆ * g⁻¹)⁻¹ * x) - coefficientMap ρ k u x =
      (coefficientMap ρ k (ρ b⁻¹ v - v) (a * y) - coefficientMap ρ k (ρ b⁻¹ v - v) y) -
      (coefficientMap ρ k (ρ a⁻¹ v - v) (b * y) - coefficientMap ρ k (ρ a⁻¹ v - v) y) := by
  dsimp only
  simp only [map_sub, Pi.sub_apply, coefficientMap_translate, inv_inv,
    commutatorElement_def, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  ring

/-- Displacement of a transported unit vector is controlled by compressed displacement and leakage. -/
theorem transported_vector_displacement_le (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (u : U) (hu : ‖(u : E)‖ = 1) (a g : G) :
    ‖ρ a (ρ g (u : E)) - ρ g (u : E)‖ ≤
      representationDisplacement ρ U a + 2 * ‖projectionLeakage U (orthogonalOperator (ρ g))‖ := by
  let T := (orthogonalOperator (ρ a) - 1) * orthogonalOperator (ρ g) * U.starProjection
  have hTu : T (u : E) = ρ a (ρ g (u : E)) - ρ g (u : E) := by
    simp [T, orthogonalOperator, U.starProjection_eq_self_iff.mpr u.property]
  have hnorm := T.le_opNorm (u : E)
  rw [hTu, hu, mul_one] at hnorm
  exact hnorm.trans (orthogonal_displacement_transport_le U (ρ a) (ρ g))

variable [DecidableEq G]

/-- The pointwise commutator estimate, with an explicit constant and the one-sided
leakage appropriate to left conjugation. No evaluation-vector norm occurs. -/
theorem coefficient_commutator_pointwise_le (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgradient : ∀ (v : E) (x : G), (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      (coefficientMap ρ k v (x * s) - coefficientMap ρ k v x) ^ 2 ≤ ‖v‖ ^ 2)
    (u : U) (hu : ‖(u : E)‖ = 1) {a b g x : G} {L : ℕ}
    (ha : a ∈ wordBall S L) (hb : b ∈ wordBall S L)
    (hg : g ∈ wordBall S L) (hx : x ∈ wordBall S L) :
    |coefficientMap ρ k (u : E) ((g * ⁅a, b⁆ * g⁻¹)⁻¹ * x) - coefficientMap ρ k (u : E) x| ≤
      9 * (L : ℝ) * Real.sqrt S.card * (representationDisplacement ρ U a +
        representationDisplacement ρ U b + 4 * ‖projectionLeakage U (orthogonalOperator (ρ g⁻¹))‖) := by
  let v := ρ g⁻¹ (u : E)
  let y := b⁻¹ * a⁻¹ * g⁻¹ * x
  have hy : y ∈ wordBall S (4 * L) := by
    have h := wordBall_mul_mem S (wordBall_mul_mem S
      (wordBall_mul_mem S (wordBall_inv_mem S hsym hb) (wordBall_inv_mem S hsym ha))
      (wordBall_inv_mem S hsym hg)) hx
    convert h using 1; congr 1; omega
  have hay : a * y ∈ wordBall S (5 * L) := by
    convert wordBall_mul_mem S ha hy using 1; congr 1; omega
  have hby : b * y ∈ wordBall S (5 * L) := by
    convert wordBall_mul_mem S hb hy using 1; congr 1; omega
  have hβ := coefficient_two_wordBalls_le ρ k (ρ b⁻¹ v - v) S hS
    (hgradient _) hay hy
  have hα := coefficient_two_wordBalls_le ρ k (ρ a⁻¹ v - v) S hS
    (hgradient _) hby hy
  have hnβ := transported_vector_displacement_le ρ U u hu b⁻¹ g⁻¹
  have hnα := transported_vector_displacement_le ρ U u hu a⁻¹ g⁻¹
  rw [representationDisplacement_inv] at hnβ hnα
  change ‖ρ b⁻¹ v - v‖ ≤ _ at hnβ
  change ‖ρ a⁻¹ v - v‖ ≤ _ at hnα
  have hid := coefficient_commutator_identity ρ k (u : E) a b g x
  change coefficientMap ρ k (u : E) ((g * ⁅a, b⁆ * g⁻¹)⁻¹ * x) - coefficientMap ρ k (u : E) x =
    (coefficientMap ρ k (ρ b⁻¹ v - v) (a * y) - coefficientMap ρ k (ρ b⁻¹ v - v) y) -
    (coefficientMap ρ k (ρ a⁻¹ v - v) (b * y) - coefficientMap ρ k (ρ a⁻¹ v - v) y) at hid
  rw [hid]
  have htriangle := abs_sub
    (coefficientMap ρ k (ρ b⁻¹ v - v) (a * y) - coefficientMap ρ k (ρ b⁻¹ v - v) y)
    (coefficientMap ρ k (ρ a⁻¹ v - v) (b * y) - coefficientMap ρ k (ρ a⁻¹ v - v) y)
  push_cast at hα hβ
  calc
    _ ≤ 9 * (L : ℝ) * Real.sqrt S.card * (‖ρ b⁻¹ v - v‖ + ‖ρ a⁻¹ v - v‖) := by
      nlinarith only [htriangle, hα, hβ]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The actual word-length leakage bound makes the pointwise estimate uniform on a ball. -/
theorem coefficient_commutator_pointwise_wordBall_le (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgradient : ∀ (v : E) (x : G), (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      (coefficientMap ρ k v (x * s) - coefficientMap ρ k v x) ^ 2 ≤ ‖v‖ ^ 2)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    (u : U) (hu : ‖(u : E)‖ = 1) {a b g x : G} {L : ℕ}
    (ha : a ∈ wordBall S L) (hb : b ∈ wordBall S L)
    (hg : g ∈ wordBall S L) (hx : x ∈ wordBall S L) :
    |coefficientMap ρ k (u : E) ((g * ⁅a, b⁆ * g⁻¹)⁻¹ * x) - coefficientMap ρ k (u : E) x| ≤
      9 * (L : ℝ) * Real.sqrt S.card * (representationDisplacement ρ U a +
        representationDisplacement ρ U b + 4 * (L : ℝ) * δ) := by
  have h := coefficient_commutator_pointwise_le ρ k U S hS hsym hgradient u hu ha hb hg hx
  have hl := representation_leakage_wordBall_le ρ U S hδ hleak (wordBall_inv_mem S hsym hg)
  change ‖projectionLeakage U (orthogonalOperator (ρ g⁻¹))‖ ≤ (L : ℝ) * δ at hl
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

/-- Small commutator entries and small conjugator leakage give uniform pointwise locality. -/
theorem coefficient_commutator_pointwise_of_small_entries (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgradient : ∀ (v : E) (x : G), (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      (coefficientMap ρ k v (x * s) - coefficientMap ρ k v x) ^ 2 ≤ ‖v‖ ^ 2)
    (u : U) (hu : ‖(u : E)‖ = 1) {a b g x : G} {L : ℕ} {τ : ℝ}
    (ha : a ∈ wordBall S L) (hb : b ∈ wordBall S L)
    (hg : g ∈ wordBall S L) (hx : x ∈ wordBall S L)
    (haτ : representationDisplacement ρ U a ≤ τ) (hbτ : representationDisplacement ρ U b ≤ τ)
    (hgτ : ‖projectionLeakage U (orthogonalOperator (ρ g⁻¹))‖ ≤ τ) :
    |coefficientMap ρ k (u : E) ((g * ⁅a, b⁆ * g⁻¹)⁻¹ * x) - coefficientMap ρ k (u : E) x| ≤
      54 * (L : ℝ) * Real.sqrt S.card * τ := by
  have h := coefficient_commutator_pointwise_le ρ k U S hS hsym hgradient u hu ha hb hg hx
  have hbound := mul_le_mul_of_nonneg_left
    (show representationDisplacement ρ U a + representationDisplacement ρ U b +
      4 * ‖projectionLeakage U (orthogonalOperator (ρ g⁻¹))‖ ≤ 6 * τ by linarith)
    (show 0 ≤ 9 * (L : ℝ) * Real.sqrt S.card by positivity)
  nlinarith only [h, hbound]

end Vtlean.Finitary
