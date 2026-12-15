import Vtlean.Finitary.SubgroupDerived

/-! # Derived generators using conjugators in the original Cayley metric -/

open scoped commutatorElement

namespace Vtlean.Finitary

variable {G : Type*} [Group G]

/-- The commutator containment extends from a set to its actual subgroup closure. -/
theorem commutator_mem_of_closure_right (A : Set G) (N : Subgroup G) [N.Normal]
    (a : G) (hA : ∀ s ∈ A, ⁅a, s⁆ ∈ N) {b : G} (hb : b ∈ Subgroup.closure A) :
    ⁅a, b⁆ ∈ N := by
  refine Subgroup.closure_induction (fun s hs => hA s hs) ?_
    (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_) hb
  · simp
  · rw [commutatorElement_mul_right_eq_mul_conj]
    simpa only [mul_assoc] using N.mul_mem hx
      (Subgroup.Normal.conj_mem inferInstance _ hy x)
  · rw [commutatorElement_inv_right]
    have hi : ⁅x, a⁆ ∈ N := by simpa only [commutatorElement_inv] using N.inv_mem hx
    simpa only [inv_inv] using Subgroup.Normal.conj_mem (H := N) inferInstance _ hi x⁻¹

/-- For a normally embedded generated subgroup, ambient normal closure of its
generator commutators is exactly its derived subgroup. -/
theorem normalClosure_generatorCommutators_of_normal (A : Finset G)
    (hnormal : (Subgroup.closure (A : Set G)).Normal) :
    Subgroup.normalClosure (generatorCommutators A) =
      ⁅Subgroup.closure (A : Set G), Subgroup.closure (A : Set G)⁆ := by
  let := hnormal
  let N := Subgroup.normalClosure (generatorCommutators A)
  have hbase (a : G) (ha : a ∈ A) (b : G) (hb : b ∈ A) : ⁅a, b⁆ ∈ N :=
    Subgroup.subset_normalClosure ⟨a, ha, b, hb, rfl⟩
  have hfirst (a : G) (ha : a ∈ A) (b : G)
      (hb : b ∈ Subgroup.closure (A : Set G)) : ⁅a, b⁆ ∈ N :=
    commutator_mem_of_closure_right (A : Set G) N a (hbase a ha) hb
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro z ⟨a, ha, b, hb, rfl⟩
    exact Subgroup.commutator_mem_commutator
      (Subgroup.subset_closure ha) (Subgroup.subset_closure hb)
  · apply Subgroup.commutator_le.mpr
    intro a ha b hb
    have hba : ⁅b, a⁆ ∈ N :=
      commutator_mem_of_closure_right (A : Set G) N b
        (fun s hs => by simpa only [commutatorElement_inv] using N.inv_mem (hfirst s hs b hb)) ha
    simpa only [commutatorElement_inv] using N.inv_mem hba

variable [DecidableEq G]

/-- Generator commutators have length four times the generator radius in the
original generating set, independently of the Milnor depth. -/
theorem generatorCommutators_ambient_subset_wordBall (S A : Finset G)
    (hsymS : ∀ s ∈ S, s⁻¹ ∈ S) {L : ℕ} (hA : A ⊆ wordBall S L) :
    generatorCommutators A ⊆ (wordBall S (4 * L) : Set G) := by
  rintro z ⟨a, ha, b, hb, rfl⟩
  have h := wordBall_mul_mem S (wordBall_mul_mem S (wordBall_mul_mem S (hA ha) (hA hb))
    (wordBall_inv_mem S hsymS (hA ha))) (wordBall_inv_mem S hsymS (hA hb))
  simpa only [Finset.mem_coe, commutatorElement_def, show L + L + L + L = 4 * L by omega] using h

/-- Milnor's normal-closure construction in the original metric supplies the
actual derived subgroup, with conjugators of length less than `m`. -/
theorem generalized_milnor_derived_original_metric (S A : Finset G)
    (hsymS : ∀ s ∈ S, s⁻¹ ∈ S) (hgenS : Subgroup.closure (S : Set G) = ⊤)
    (hnormalA : (Subgroup.closure (A : Set G)).Normal) {L R m : ℕ}
    (hA : A ⊆ wordBall S L) (hrad : m * (m + 4 * L + 1) ≤ R)
    (hvol : (wordBall S R).card < 2 ^ m) :
    ∃ B : Finset G,
      (B : Set G) = boundedConjugates S (generatorCommutators A) (m - 1) ∧
      Subgroup.closure (B : Set G) =
        ⁅Subgroup.closure (A : Set G), Subgroup.closure (A : Set G)⁆ ∧
      (∀ b ∈ B, b⁻¹ ∈ B) ∧ B ⊆ wordBall S (4 * L + 2 * (m - 1)) ∧
      ∀ b ∈ B, ∃ a ∈ A, ∃ c ∈ A, ∃ g ∈ wordBall S (m - 1),
        b = g * ⁅a, c⁆ * g⁻¹ := by
  obtain ⟨B, hB, hclosure, hshort⟩ := generalized_milnor_finite_generators S
    (generatorCommutators A) hsymS hgenS
    (generatorCommutators_ambient_subset_wordBall S A hsymS hA) hrad hvol
  refine ⟨B, hB, hclosure.trans (normalClosure_generatorCommutators_of_normal A hnormalA),
    ?_, hshort, ?_⟩
  · intro b hb
    have hb' : b ∈ boundedConjugates S (generatorCommutators A) (m - 1) := by rwa [← hB]
    have hi := boundedConjugates_inv_mem S (generatorCommutators A)
      (fun _ ht => generatorCommutators_inv_mem A ht) hb'
    rwa [← hB] at hi
  · intro b hb
    have hb' : b ∈ boundedConjugates S (generatorCommutators A) (m - 1) := by rwa [← hB]
    obtain ⟨g, hg, _, ⟨a, ha, c, hc, rfl⟩, heq⟩ := hb'
    exact ⟨a, ha, c, hc, g, hg, heq⟩

end Vtlean.Finitary
