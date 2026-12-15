import Vtlean.Finitary.BoxContraction

/-! # One finite-cover collision and its contracting normal closure

The revised box principle needs a nonidentity element and its normal closure.
There is no finite-index or occupied-cell-stabilization hypothesis.
-/

namespace Vtlean.Finitary

/-- More points than covering cells give a distinct pair at distance at most `2ε`.
Only the finite set under consideration must be covered. -/
theorem exists_close_pair_of_finite_cover {Y X : Type*} [PseudoMetricSpace X]
    (A : Finset Y) (f : Y → X) (C : Finset X) {ε : ℝ}
    (hcover : ∀ y ∈ A, ∃ x ∈ C, dist (f y) x ≤ ε) (hcard : C.card < A.card) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ dist (f a) (f b) ≤ 2 * ε := by
  classical
  have hex (a : A) : ∃ x ∈ C, dist (f a.val) x ≤ ε := hcover a.val a.property
  let c (a : A) : X := Classical.choose (hex a)
  have hc (a : A) : c a ∈ C ∧ dist (f a.val) (c a) ≤ ε := Classical.choose_spec (hex a)
  have hcard' : C.card < (Finset.univ : Finset A).card := by simpa using hcard
  obtain ⟨a, _, b, _, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard'
    (f := c) (fun a _ => (hc a).1)
  refine ⟨a.val, a.property, b.val, b.property, (fun h => hab (Subtype.ext h)), ?_⟩
  have hb : dist (f b.val) (c a) ≤ ε := by rw [heq]; exact (hc b).2
  linarith [dist_triangle_right (f a.val) (f b.val) (c a), (hc a).2]

variable {G : Type*} [Group G]

/-- Adjoining the inverse does not change the normal closure of a single element. -/
theorem normalClosure_pair_inverse (z : G) :
    Subgroup.normalClosure ({z, z⁻¹} : Set G) = Subgroup.normalClosure ({z} : Set G) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact Subgroup.subset_normalClosure (by simp)
    · have ht' : t = z⁻¹ := Set.mem_singleton_iff.mp ht
      subst t
      exact (Subgroup.normalClosure ({z} : Set G)).inv_mem
        (Subgroup.subset_normalClosure (by simp))
  · exact Subgroup.normalClosure_mono (by intro t ht; rcases Set.mem_singleton_iff.mp ht with rfl; simp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [DecidableEq G]

/-- A collision in the compressed operator ball supplies a nonidentity short element. -/
theorem exists_nonidentity_displacement_of_cover (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (C : Finset (U →L[ℝ] U))
    {n : ℕ} {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hcover : ∀ g ∈ wordBall S n, ∃ x ∈ C, dist (representationCompression ρ U g) x ≤ ε)
    (hcard : C.card < (wordBall S n).card)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ) :
    ∃ z : G, z ≠ 1 ∧ z ∈ wordBall S (2 * n) ∧
      representationDisplacement ρ U z ≤ 2 * ε + 2 * (n : ℝ) * δ := by
  obtain ⟨a, ha, b, hb, hab, hd⟩ :=
    exists_close_pair_of_finite_cover (wordBall S n) (representationCompression ρ U) C hcover hcard
  refine ⟨a⁻¹ * b, ?_, ?_, ?_⟩
  · intro h
    apply hab
    exact inv_mul_eq_one.mp h
  · simpa only [two_mul] using wordBall_mul_mem S (wordBall_inv_mem S hsym ha) hb
  · have h := representationDisplacement_quotient_le ρ U a b
    have hla := representation_leakage_wordBall_le ρ U S hδ hleak ha
    have hlb := representation_leakage_wordBall_le ρ U S hδ hleak hb
    change ‖projectionLeakage U (orthogonalOperator (ρ a))‖ ≤ _ at hla
    change ‖projectionLeakage U (orthogonalOperator (ρ b))‖ ≤ _ at hlb
    linarith

/-- The actual normal closure of a nonidentity element has short contracting generators.
Its generating set is exactly all bounded conjugates of the element and its inverse. -/
theorem exists_contracting_normal_generators_of_element (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {z : G} (hz : z ≠ 1) {L R m : ℕ} (hzL : z ∈ wordBall S L)
    {η δ : ℝ} (hδ : 0 ≤ δ) (hzη : representationDisplacement ρ U z ≤ η)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    (hrad : m * (m + L + 1) ≤ R) (hvol : (wordBall S R).card < 2 ^ m) :
    ∃ V : Finset G,
      (V : Set G) = boundedConjugates S ({z, z⁻¹} : Set G) (m - 1) ∧
      Subgroup.closure (V : Set G) = Subgroup.normalClosure ({z} : Set G) ∧
      z ∈ V ∧ (∀ v ∈ V, v⁻¹ ∈ V) ∧ V ⊆ wordBall S (L + 2 * (m - 1)) ∧
      (Subgroup.closure (V : Set G)).Normal ∧ Subgroup.closure (V : Set G) ≠ ⊥ ∧
      ∀ v ∈ V, representationDisplacement ρ U v ≤ η + 2 * ((m - 1 : ℕ) : ℝ) * δ := by
  have hpair : ({z, z⁻¹} : Set G) ⊆ (wordBall S L : Set G) := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact hzL
    · have ht' : t = z⁻¹ := Set.mem_singleton_iff.mp ht
      subst t
      exact wordBall_inv_mem S hsym hzL
  have hsympair : ∀ t ∈ ({z, z⁻¹} : Set G), t⁻¹ ∈ ({z, z⁻¹} : Set G) := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
    rcases ht with rfl | rfl <;> simp
  obtain ⟨V, hV, hclosure, hball⟩ :=
    generalized_milnor_finite_generators S ({z, z⁻¹} : Set G) hsym hgen hpair hrad hvol
  rw [normalClosure_pair_inverse] at hclosure
  have hzV : z ∈ V := by
    have h := subset_boundedConjugates S ({z, z⁻¹} : Set G) (m - 1) (Set.mem_insert z _)
    rw [← hV] at h
    exact h
  have hsymV : ∀ v ∈ V, v⁻¹ ∈ V := by
    intro v hv
    have hv' : v ∈ boundedConjugates S ({z, z⁻¹} : Set G) (m - 1) := by rw [← hV]; exact hv
    have hi := boundedConjugates_inv_mem S _ hsympair hv'
    rw [← hV] at hi
    exact hi
  have hnormal : (Subgroup.closure (V : Set G)).Normal := by rw [hclosure]; infer_instance
  have hnontrivial : Subgroup.closure (V : Set G) ≠ ⊥ := by
    intro heq
    have hmem := Subgroup.subset_closure (show z ∈ (V : Set G) from hzV)
    rw [heq] at hmem
    exact hz hmem
  refine ⟨V, hV, hclosure, hzV, hsymV, hball, hnormal, hnontrivial, ?_⟩
  intro v hv
  have hv' : v ∈ boundedConjugates S ({z, z⁻¹} : Set G) (m - 1) := by rw [← hV]; exact hv
  obtain ⟨g, hg, t, ht, rfl⟩ := hv'
  have htη : representationDisplacement ρ U t ≤ η := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact hzη
    · simpa using hzη
  have hlg := representation_leakage_wordBall_le ρ U S hδ hleak (wordBall_inv_mem S hsym hg)
  change ‖projectionLeakage U (orthogonalOperator (ρ g⁻¹))‖ ≤ _ at hlg
  have hc := representationDisplacement_conjugate_le ρ U g t
  linarith

/-- A single finite-cover collision constructs a nontrivial contracting normal subgroup.
The radius depends on the collision ball and conjugators, not the number of cells. -/
theorem exists_nontrivial_contracting_normal_generators_of_cover (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (C : Finset (U →L[ℝ] U)) {n R m : ℕ} {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hcover : ∀ g ∈ wordBall S n, ∃ x ∈ C, dist (representationCompression ρ U g) x ≤ ε)
    (hcard : C.card < (wordBall S n).card)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    (hrad : m * (m + 2 * n + 1) ≤ R) (hvol : (wordBall S R).card < 2 ^ m) :
    ∃ z : G, z ≠ 1 ∧ ∃ V : Finset G,
      (V : Set G) = boundedConjugates S ({z, z⁻¹} : Set G) (m - 1) ∧
      Subgroup.closure (V : Set G) = Subgroup.normalClosure ({z} : Set G) ∧
      z ∈ V ∧ (∀ v ∈ V, v⁻¹ ∈ V) ∧ V ⊆ wordBall S (2 * n + 2 * (m - 1)) ∧
      (Subgroup.closure (V : Set G)).Normal ∧ Subgroup.closure (V : Set G) ≠ ⊥ ∧
      ∀ v ∈ V, representationDisplacement ρ U v ≤
        2 * ε + ((2 * n + 2 * (m - 1) : ℕ) : ℝ) * δ := by
  obtain ⟨z, hz, hzL, hdisp⟩ := exists_nonidentity_displacement_of_cover ρ U S hsym C hδ hcover hcard hleak
  obtain ⟨V, hV, hclosure, hzV, hsymV, hball, hnormal, hnontrivial, hcontract⟩ :=
    exists_contracting_normal_generators_of_element ρ U S hsym hgen hz hzL hδ hdisp hleak hrad hvol
  refine ⟨z, hz, V, hV, hclosure, hzV, hsymV, hball, hnormal, hnontrivial, ?_⟩
  intro v hv
  have h := hcontract v hv
  push_cast
  linarith

end Vtlean.Finitary
