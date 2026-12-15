import Vtlean.Finitary.SingleCollision
import Vtlean.Finitary.MilnorRealRadius

/-! # The single-collision construction at real radii

This includes the revised manuscript's fixed `0.001` covering radius and
`0.01` contraction target. Cover cardinality and scalar scale estimates are
explicit hypotheses, not assumed conclusions about the subgroup.
-/

namespace Vtlean.Finitary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : Type*} [Group G] [DecidableEq G]

/-- Real collision radius and Milnor budget produce generators in the actual `4L` ball. -/
theorem exists_nontrivial_contracting_normal_generators_real (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (C : Finset (U →L[ℝ] U)) {L R ε δ : ℝ} {m : ℕ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hcover : ∀ g ∈ wordBall S ⌊L⌋₊, ∃ x ∈ C, dist (representationCompression ρ U g) x ≤ ε)
    (hcard : C.card < (wordBall S ⌊L⌋₊).card)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    (hmL : (m : ℝ) ≤ L) (hrad : (m : ℝ) * ((m : ℝ) + 2 * L + 1) ≤ R)
    (hvol : (wordBall S ⌊R⌋₊).card < 2 ^ m) :
    ∃ z : G, z ≠ 1 ∧ ∃ V : Finset G,
      (V : Set G) = boundedConjugates S ({z, z⁻¹} : Set G) (m - 1) ∧
      Subgroup.closure (V : Set G) = Subgroup.normalClosure ({z} : Set G) ∧
      z ∈ V ∧ (∀ v ∈ V, v⁻¹ ∈ V) ∧ V ⊆ wordBall S ⌊4 * L⌋₊ ∧
      (Subgroup.closure (V : Set G)).Normal ∧ Subgroup.closure (V : Set G) ≠ ⊥ ∧
      ∀ v ∈ V, representationDisplacement ρ U v ≤ 2 * ε + 4 * L * δ := by
  have hfloor := Nat.floor_le hL
  have hrad' : m * (m + 2 * ⌊L⌋₊ + 1) ≤ ⌊R⌋₊ := by
    apply Nat.le_floor
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨z, hz, V, hV, hclosure, hzV, hsymV, hball, hnormal, hnontrivial, hcontract⟩ :=
    exists_nontrivial_contracting_normal_generators_of_cover ρ U S hsym hgen C
      hδ hcover hcard hleak hrad' hvol
  have hm : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  have hlength : ((2 * ⌊L⌋₊ + 2 * (m - 1) : ℕ) : ℝ) ≤ 4 * L := by
    push_cast
    linarith
  refine ⟨z, hz, V, hV, hclosure, hzV, hsymV, ?_, hnormal, hnontrivial, ?_⟩
  · exact fun v hv => wordBall_mono S (Nat.le_floor hlength) (hball hv)
  · intro v hv
    have h := hcontract v hv
    have hbound := mul_le_mul_of_nonneg_right hlength hδ
    linarith

/-- A `0.001` cover and the remaining scalar leakage budget give `0.01` contraction. -/
theorem exists_nontrivial_normal_generators_fixed_cover (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (C : Finset (U →L[ℝ] U)) {L R δ : ℝ} {m : ℕ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hcover : ∀ g ∈ wordBall S ⌊L⌋₊,
      ∃ x ∈ C, dist (representationCompression ρ U g) x ≤ 0.001)
    (hcard : C.card < (wordBall S ⌊L⌋₊).card)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    (hmL : (m : ℝ) ≤ L) (hrad : (m : ℝ) * ((m : ℝ) + 2 * L + 1) ≤ R)
    (hvol : (wordBall S ⌊R⌋₊).card < 2 ^ m) (hsmall : 4 * L * δ ≤ 0.008) :
    ∃ V : Finset G, (∀ v ∈ V, v⁻¹ ∈ V) ∧ V ⊆ wordBall S ⌊4 * L⌋₊ ∧
      (Subgroup.closure (V : Set G)).Normal ∧ Subgroup.closure (V : Set G) ≠ ⊥ ∧
      ∀ v ∈ V, representationDisplacement ρ U v ≤ 0.01 := by
  obtain ⟨_, _, V, _, _, _, hsymV, hball, hnormal, hnontrivial, hcontract⟩ :=
    exists_nontrivial_contracting_normal_generators_real ρ U S hsym hgen C hL hδ
      hcover hcard hleak hmL hrad hvol
  refine ⟨V, hsymV, hball, hnormal, hnontrivial, ?_⟩
  intro v hv
  have h := hcontract v hv
  norm_num at h
  linarith

/-- A cover of the whole unit operator ball applies to the actual compressed action. -/
theorem exists_nontrivial_normal_generators_unit_ball_cover (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (C : Finset (U →L[ℝ] U)) {L R δ : ℝ} {m : ℕ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hcover : ∀ A : U →L[ℝ] U, ‖A‖ ≤ 1 → ∃ x ∈ C, dist A x ≤ 0.001)
    (hcard : C.card < (wordBall S ⌊L⌋₊).card)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    (hmL : (m : ℝ) ≤ L) (hrad : (m : ℝ) * ((m : ℝ) + 2 * L + 1) ≤ R)
    (hvol : (wordBall S ⌊R⌋₊).card < 2 ^ m) (hsmall : 4 * L * δ ≤ 0.008) :
    ∃ V : Finset G, (∀ v ∈ V, v⁻¹ ∈ V) ∧ V ⊆ wordBall S ⌊4 * L⌋₊ ∧
      (Subgroup.closure (V : Set G)).Normal ∧ Subgroup.closure (V : Set G) ≠ ⊥ ∧
      ∀ v ∈ V, representationDisplacement ρ U v ≤ 0.01 :=
  exists_nontrivial_normal_generators_fixed_cover ρ U S hsym hgen C hL hδ
    (fun g _ => hcover _ (representationCompression_norm_le ρ U g))
    hcard hleak hmL hrad hvol hsmall

end Vtlean.Finitary
