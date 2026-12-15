import Vtlean.Finitary.WordBallTransport
import Vtlean.Finitary.MilnorDerived
import Vtlean.Finitary.FiniteCellNormal
import Mathlib.Algebra.Group.Subgroup.Ker

/-! # Short derived generators inside an arbitrary generated subgroup

Milnor's theorem is applied to the subgroup with its own generators and metric,
then transported back to the ambient group. No ambient normality is required.
-/

open scoped commutatorElement

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]

omit [DecidableEq G] in
/-- The bounded commutator seed set is symmetric by interchanging its two entries. -/
theorem generatorCommutators_inv_mem (A : Finset G) {x : G}
    (hx : x ∈ generatorCommutators A) : x⁻¹ ∈ generatorCommutators A := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact ⟨b, hb, a, ha, commutatorElement_inv a b⟩

/-- Short symmetric generators of the derived subgroup of `closure A`, retaining
an actual conjugated-commutator witness for every generator. -/
theorem generalized_milnor_derived_subgroup (A : Finset G)
    (hsym : ∀ a ∈ A, a⁻¹ ∈ A) {R m : ℕ}
    (hrad : m * (m + 5) ≤ R) (hvol : (wordBall A R).card < 2 ^ m) :
    ∃ B : Finset G,
      Subgroup.closure (B : Set G) = ⁅Subgroup.closure (A : Set G), Subgroup.closure (A : Set G)⁆ ∧
      (∀ b ∈ B, b⁻¹ ∈ B) ∧ B ⊆ wordBall A (2 * m + 2) ∧
      ∀ b ∈ B, ∃ a ∈ A, ∃ c ∈ A, ∃ g ∈ wordBall A (m - 1), b = g * ⁅a, c⁆ * g⁻¹ := by
  classical
  let H := Subgroup.closure (A : Set G)
  let T : Finset H := A.subtype (fun x => x ∈ H)
  have hT (x : H) : x ∈ T ↔ (x : G) ∈ A := Finset.mem_subtype
  have himage : T.image H.subtype = A := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (hT y).mp hy
    · intro hx
      exact Finset.mem_image.mpr ⟨⟨x, Subgroup.subset_closure hx⟩, (hT _).mpr hx, rfl⟩
  have hball (n : ℕ) : (wordBall T n).image H.subtype = wordBall A n := by
    rw [wordBall_image, himage]
  have hgen : Subgroup.closure (T : Set H) = ⊤ := by
    have hset : (T : Set H) = H.subtype ⁻¹' (A : Set G) := by ext x; exact hT x
    rw [hset]
    exact Subgroup.closure_preimage_eq_top (A : Set G)
  have hsymT : ∀ t ∈ T, t⁻¹ ∈ T := by
    intro t ht
    exact (hT _).mpr (hsym _ ((hT t).mp ht))
  have hvolT : (wordBall T R).card < 2 ^ m := by
    rw [← Finset.card_image_of_injective _ H.subtype_injective, hball]
    exact hvol
  obtain ⟨B, hB, hclosure, hshort⟩ := generalized_milnor_derived T hsymT hgen hrad hvolT
  refine ⟨B.image H.subtype, ?_, ?_, ?_, ?_⟩
  · rw [Finset.coe_image, ← MonoidHom.map_closure, hclosure, Subgroup.map_subtype_commutator]
  · intro b hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    apply Finset.mem_image.mpr
    refine ⟨v⁻¹, ?_, map_inv H.subtype v⟩
    have hv' : v ∈ boundedConjugates T (generatorCommutators T) (m - 1) := by rwa [← hB]
    have hi := boundedConjugates_inv_mem T (generatorCommutators T)
      (fun _ ht => generatorCommutators_inv_mem T ht) hv'
    rwa [← hB] at hi
  · intro b hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    rw [← hball]
    exact Finset.mem_image.mpr ⟨v, hshort hv, rfl⟩
  · intro b hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    have hv' : v ∈ boundedConjugates T (generatorCommutators T) (m - 1) := by rwa [← hB]
    obtain ⟨g, hg, t, ⟨a, ha, c, hc, rfl⟩, hv⟩ := hv'
    refine ⟨a, (hT _).mp ha, c, (hT _).mp hc, g, ?_, ?_⟩
    · rw [← hball]
      exact Finset.mem_image.mpr ⟨g, hg, rfl⟩
    · exact congrArg H.subtype hv

end Vtlean.Finitary
